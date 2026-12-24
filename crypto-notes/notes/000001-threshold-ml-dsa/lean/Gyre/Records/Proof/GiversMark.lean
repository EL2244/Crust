import Gyre.Records.Statement.Givers
import Gyre.Records.Proof.FollowGiftless
import Gyre.Records.Proof.FollowStill
import Gyre.Records.Proof.InvHost
import Gyre.Records.Proof.InvLink
import Gyre.Reshare.Proof.Points
/-! # On the ideal service a newcomer reads what honest givers have sent -/
noncomputable section
namespace Gyre.Records.Givers
open Common Classical Finset Function
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Party Suite Poly Members)
open Gyre.Reshare (slice pick)
open Gyre.Keyed (Key Nil Long)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α : Type}
  {g : (x : In p π) → x.Out} {z : Seeds p.N π} {s s' : State p π} {b b' : Book p.N π} {gf gf' : ℕ → Party p → Vec 5 Fq}

/-- The ideal service beside a whole table. -/
def whole (g : (x : In p π) → x.Out) (z : Seeds p.N π) : Reader z (Book p.N π) where
  g | .inl x, b => Env.closed.law (service p.C True True z x b) | .inr x, b => .pure (g x, b)
  bk := id
  Val _ x v := v = g x
  keeps _ _ _ _ _ _ h := h
  read x t r hr := by cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨rfl, fun _ => ⟨rfl, fun _ h => h.symm⟩⟩
  serve _ _ _ hr := hr
theorem fixed_within (c : Code p π α) (b) : fixed g (within z b c) = lawWith (whole g z).g c b := by
  refine (fixed_serve _ _ c b).trans (congrArg (lawWith · c b) ?_)
  funext x b
  cases x with
  | inl x => exact (congrArg _ (service_closed z x b)).trans (fixed_closed _ _)
  | inr x => rfl
theorem runs_ask {x : In p π} {a} (h : (whole g z).Runs (ask x) b a b') : a = g x := by
  rw [Reader.Runs, ask, lawWith_call] at h
  cases (PMF.mem_support_pure_iff ..).1 h; rfl
/-- Calls that leave the service as it is. -/
def idle : Service p.N π ⊕ In p π → Prop | .inl (.verify ..) | .inl (.decaps ..) | .inr _ => True | _ => False
theorem idle_arrive (σ j) (sid : Batch p π) (V links gifts) :
    Path idle (fun _ _ => True) (fun _ => True) (arrive enc σ j sid V links gifts) := by
  have sg (i m σ) : Path idle (fun _ _ => True) (fun _ => True) (signedBy enc i m σ) := by
    cases σ; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
  obtain ⟨_ | _ | _, M⟩ := sid
  · trivial
  · trivial
  rw [arrive_reshare]
  cases σ.slot _ with
  | none => trivial
  | some b =>
    refine Path.bind (mid := fun _ => True) (Path.map (Path.each' fun _ => sg ..) fun _ _ => trivial) fun _ _ => ?_
    split; swap; · trivial
    rw [gather_eq]
    refine Path.map (Path.each' fun i => ?_) fun _ _ => trivial
    unfold gatherAt
    rcases gifts i with _ | y
    · trivial
    refine Path.bind (sg ..) fun _ _ => ?_
    split; swap; · trivial
    cases y.1 j
    · trivial
    · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
theorem misread_book {x a} (h : (whole g z).Runs (misread enc s x) b a b') : b' = b := by
  have idl : Path idle (fun _ _ => True) (fun _ => True) (misread enc s x) := by
    unfold misread; split
    exacts [Path.map (idle_arrive ..) fun _ _ => trivial, trivial]
  refine (Path.holds (Inv := (· = b)) (fun c u ok e r hr => ⟨trivial, ?_⟩) idl rfl _ h).2
  subst e
  rcases c with c | c
  · refine Reader.closed_support (P := fun r : _ × Book p.N π => r.2 = u) ?_ hr
    cases c <;> first | exact ok.elim | simp only [service, serveWith]
    exacts [rfl, lv_map _ fun _ => rfl]
  · cases (PMF.mem_support_pure_iff ..).1 hr; rfl

/-- Each signed parcel on a link is the noted share under the stream. -/
def Wrapped (g : (x : In p π) → x.Out) (z : Seeds p.N π) (enc : Text p π → Bytes) (gf : ℕ → Party p → Vec 5 Fq) (b : Book p.N π) : Prop :=
  ∀ i sid V a, (i, enc (.gift sid V a)) ∈ b.signed → ∀ j ∉ p.C, ∀ w ∈ a j, ∀ K ∈ secret z (sid.1.taker j) w.1,
    w.2 = fun k : Fin (5 * 256) => gf ((sid.2 i).getD 0) j k + nth (g (.give K w.1 sid V i j) : Long) k
/-- A stored name comes from a fit one. -/
def Lined (s : State p π) : Prop := ∀ x ∈ s.disk, ∀ o R r M V, x.2.1 = .moved o R r M V → o.bare.Fit
/-- Process `n` has sent its shares in this resharing. -/
def Gave (s : State p π) (n : ℕ) (i : Party p) (old : Label p π) (R : Record p π) (r : ℕ) (M : Members p) (V : Script p π) : Prop :=
  ∃ x ∈ s.procs[n]?, x.party = i ∧ x.job = .reshare old R r ∧ x.members.map (·.1) = some M ∧ .shares V [] ∈ x.said
/-- The noted shares for an honest party disagree. -/
def Parted (s : State p π) (gf : ℕ → Party p → Vec 5 Fq) : Prop := ∃ old R r M V, ∃ j ∉ p.C, old.bare.Fit ∧
  ¬ ∃ P : Fin (5 * 256) → Poly p, ∀ k, old.record.com.cut (P k) = P k ∧ ∀ n i, Gave s n i old R r M V → old.record.com.at (P k) i = gf n j k
theorem Lined.fit (L : Lined s) {i a} (h : (s.stored i a).isSome) (fit : a.record.com.Fit) : a.bare.Fit := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  cases a with
  | born => exact fit
  | moved => exact ⟨L _ (stored_mem hv) _ _ _ _ _ rfl, fit⟩
theorem Gave.later (l : s.Later s') {n i old R r M V} (h : Gave s n i old R r M V) : Gave s' n i old R r M V := by
  obtain ⟨x, hx, a, c, d, e⟩ := h
  obtain ⟨y, hy, a', c', -, e', d'⟩ := l.procs n x hx
  exact ⟨y, hy, a'.trans a, c'.trans c, (d' (by cases hm : x.members <;> simp_all)).1 ▸ d, e' _ e⟩
theorem Parted.later (l : s.Later s') (k : ∀ n i old R r M V, Gave s n i old R r M V → gf' n = gf n) (h : Parted s gf) : Parted s' gf' := by
  obtain ⟨old, R, r, M, V, j, hj, fit, no⟩ := h
  exact ⟨old, R, r, M, V, j, hj, fit, fun ⟨P, hP⟩ => no ⟨P, fun c => ⟨(hP c).1, fun n i h => k _ _ _ _ _ _ _ h ▸ (hP c).2 n i (h.later l)⟩⟩⟩
theorem Parted.disagree (N : Noted Γ H E s gf) (h : Parted s gf) : s.Disagree Γ H E := by
  obtain ⟨old, R, r, M, V, j, hj, fit, no⟩ := h
  refine ⟨old, R, r, M, V, j, fit, fun ⟨P, hP⟩ => no ⟨P, fun c => ⟨(hP c).1, ?_⟩⟩⟩
  rintro n _ ⟨x, hx, rfl, a, d, e⟩
  obtain ⟨-, v, _, pl, gn⟩ := N n x hx old R r a V e
  rw [(hP c).2 x (List.mem_of_getElem? hx) a d e, pl, gn j hj]; rfl
/-- A new note leaves the shares of those that have sent alone. -/
theorem noted_gave (N : Noted Γ H E s gf) (mv) {n i old R r M V} (h : Gave s n i old R r M V) : noted Γ H E s gf mv n = gf n := by
  rcases noted_cases (Γ := Γ) (H := H) (E := E) s mv with e | ⟨m, x, v, k, old', R', r', rfl, a, c, d⟩
  · rw [e]
  rw [noted_tell a c d]
  refine update_of_ne (fun e => ?_) ..
  subst e
  obtain ⟨y, hy, -, j, -, said⟩ := h
  obtain rfl : x = y := Option.some.inj (a.symm.trans hy)
  obtain ⟨⟨U, hU, l⟩, -⟩ := N n x a old R r j V said
  have := (place_tell d hU c).1; have := l.2.2; omega
/-- The source of a signed parcel has sent its shares. -/
theorem gave_of {i sid V a} (h : Sourced z s i (.gift sid V a)) : ∃ n old R r, sid.2 i = some n ∧ sid.1 = .reshare old R r ∧
    Gave s n i old R r sid.2 V ∧ ∀ j ∈ R.com.members, j ∉ p.C → ∃ w ∈ a j, (secret z (R.keys j) w.1).isSome := by
  obtain ⟨⟨n, x⟩, hd, said, old, R, r, e, all⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := State.dealer_iff.1 hd
  exact ⟨n, old, R, r, h1, e, ⟨x, h2, h3, h4.trans e, h5, said⟩, all⟩
theorem Wrapped.note (G : Good (whole g z) enc s b) (N : Noted Γ H E s gf) (W : Wrapped g z enc gf b) (mv) :
    Wrapped g z enc (noted Γ H E s gf mv) b := fun i sid V a m => by
  obtain ⟨n, _, _, _, e, -, h, -⟩ := gave_of (G.signed i (.gift sid V a) m)
  have := W i sid V a m
  rwa [e, Option.getD_some, ← noted_gave N mv h, ← Option.getD_some (a := n) (b := 0), ← e] at this

theorem arrive_gather {σ j old R r M V links gifts got} (run : (whole g z).Runs (arrive enc σ j (.reshare old R r, M) V links gifts) b (some got) b') :
    ∃ (a : Slot π) (u : Book p.N π), σ[a.val]? = some (j, (some old, R.label, R.com), R.keys j) ∧
      (whole g z).Runs (gather enc a j (.reshare old R r, M) V gifts) u got b' ∧ ∀ i m, (whole g z).Signed u i m → (whole g z).Signed b i m := by
  rw [arrive_reshare] at run
  cases hb : σ.slot (· = (j, (some old, R.label, R.com), R.keys j)) with
  | none => rw [hb] at run; cases run.pure.1
  | some a =>
    rw [hb] at run
    obtain ⟨ok, u, r1, run⟩ := run.bind
    rcases run.ite with ⟨c, run⟩ | ⟨-, run⟩
    · obtain ⟨v, r2, e⟩ := run.map
      obtain rfl : got = v := Option.some.inj e
      exact ⟨a, u, Drawn.slot_eq hb, r2, fun _ _ => (Quiet.checkRecord ..).old r1⟩
    · cases run.pure.1
theorem gather_value {a j} {sid : Batch p π} {V gifts got} (run : (whole g z).Runs (gather enc a j sid V gifts) b got b') {i v} (h : got i = some v)
    {c σ w K} (hg : gifts i = some (c, σ)) (hw : c j = some w) (hK : uniformKey True z a w.1 = some K) :
    v = List.ofFn fun k : Fin (5 * 256) => w.2 k - nth (g (.give K w.1 sid V i j) : Long) k := by
  rw [gather_eq] at run
  obtain ⟨u, u', -, e, -⟩ := run.each i
  rw [hg, h] at e
  obtain ⟨ok, v, -, e⟩ := e.bind
  rcases e.ite with ⟨-, e⟩ | ⟨-, e⟩
  swap; · cases e.pure.1
  dsimp only at e; rw [hw] at e
  obtain ⟨K', _, r1, e⟩ := e.bind
  obtain rfl : K' = K := r1.decaps hK
  obtain ⟨y, r2, e⟩ := e.map
  rw [Option.some.inj e, runs_ask r2]
/-- A newcomer misreads only if the noted shares disagree. -/
theorem misread_parted (G : Good (whole g z) enc s b) (L : Lined s) (W : Wrapped g z enc gf b) {x a}
    (run : (whole g z).Runs (misread enc s x) b a b') (h : a) : Parted s gf := by
  unfold misread at run
  split at run
  swap; · exact (run.pure.1 ▸ h).elim
  rename_i j sid V links gifts
  obtain ⟨o, run', rfl⟩ := run.map
  clear run; have run := run'
  obtain ⟨got, ⟨⟩, no⟩ := h
  obtain ⟨old, R, r, -, e, -, hj, hm, -, fit, -, all⟩ := arrive_runs G run
  obtain ⟨job, M⟩ := sid
  cases e
  obtain ⟨a, u, sl, r2, back⟩ := arrive_gather run
  have read (i) (hi : i ∉ p.C) (v) (hv : got i = some v) : ∃ n, Gave s n i old R r M V ∧ ∀ k : Fin (5 * 256), v.getD k 0 = gf n j k := by
    obtain ⟨-, c, σ, hg, -, sg⟩ := gather_runs r2 i (by rw [hv]; rfl)
    have sg := back _ _ (sg hi)
    obtain ⟨n, _, _, _, e, ⟨⟩, gave, all⟩ := gave_of (G.signed i (.gift _ V c) sg)
    obtain ⟨w, hw, sec⟩ := all j hm hj
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 sec
    refine ⟨n, gave, fun k => ?_⟩
    rw [gather_value r2 hv hg hw ((G.secret_seed sl _).symm.trans hK), W _ _ _ _ sg j hj w hw K hK]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, dif_pos, Option.getD_some]
    rw [show M i = some n from e]
    exact add_sub_cancel_right _ _
  by_cases ex : ∃ i ∉ p.C, ∃ v, got i = some v
  swap; · exact (no ⟨0, fun k => ⟨Reshare.Committee.cut_zero _, fun i hi v hv => (ex ⟨i, hi, v, hv⟩).elim⟩⟩).elim
  obtain ⟨i, hi, v, hv⟩ := ex
  obtain ⟨n, ⟨y, hy, -, hj', -⟩, -⟩ := read i hi v hv
  refine ⟨old, R, r, M, V, j, hj, L.fit ((G.procs n y hy).holds old (by rw [hj']; rfl)) fit, fun ⟨P, hP⟩ => no ⟨P, fun k => ⟨(hP k).1, fun l hl w hw => ?_⟩⟩⟩
  obtain ⟨m, gave, val⟩ := read l hl w hw
  exact ((hP k).2 m l gave).trans (val k).symm
end Gyre.Records.Givers
