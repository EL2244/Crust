import Graupel.Proof.LastMessage.EndAll
import Graupel.Proof.Strong.MirRight
import Graupel.Proof.Strong.Ops
import Graupel.Proof.Strong.Plan
open Common Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: the layer guard drops nothing that the layer marking let through -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Game Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps Yields Output ballsOf)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends added)
open Graupel.Proof.Two.Up.Held (Rosters Look Disks Ask handing)
open Graupel.LastMessage (Does sideOk onLeft Watched)
open Graupel.OneMore (Tally Picked guard guarding marking askTop askHash)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
open Graupel.LastMessage (Made exactOp answer_step Tracks tracks_next waveOf next_grows)
open Graupel.Mirror (notes_next)
variable {E : Sign.Engine} {S : Up.Setup E} {C : Caps} {α : Type} (G : Ground C S)

theorem All.of_call {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {x : Q} {P : R x → σ → Prop} {s}
    (u : All h P (Common.call x) s) : ∀ r ∈ (h x s).support, P r.1 r.2 := fun r m =>
  u r ((PMF.mem_support_bind_iff ..).2 ⟨r, m, (PMF.mem_support_pure_iff _ _).2 rfl⟩)
theorem ite_le_of {p : Prop} [Decidable p] {a b : ℝ≥0∞} (h : p → a ≤ b) : (if p then a else 0) ≤ b := by
  split_ifs with u; exacts [h u, zero_le]
theorem does_less {Q : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {c c' : Q → Prop} {P : α → Prop} {p : Prog Q R α}
    (u : Does ok c P p) (e : ∀ x, c x → c' x) : Does ok c' P p := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact ⟨e x u.1, fun r v => ih r (u.2 r v)⟩
abbrev mu := muOf (hashOf G.top) G.κ.table.pk
theorem all_step {T : Up.Table E} (e : T.pk.encode = G.κ.table.pk.encode) (x s) (t : Marked C S) (m : G.Mirror t.2) :
    All G.HN (fun r _ => Step G.R G.N G.mu x s r.1 r.2) (answer G.R G.N T x s) t := by
  refine (All.does (I := fun t => G.Mirror t.2) (fun y t _ m r hr => ?_) (answer_step G.R G.N _ _ e x s) t m).mono fun _ _ u => u.1.2
  rcases y with y | y
  swap; · exact y.elim
  by_cases p : Plain y
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := G.mild (G.does_plain t.1.1 y t.1.2 p) ⟨m, rfl, rfl⟩ q hq
    exact ⟨this.1.1, this.2.1⟩
  cases y <;> try exact (p trivial).elim
  exacts [⟨trivial, ((G.all_opens _ _ _ t m).of_call r hr).2.1⟩, ⟨trivial, ((G.all_close _ _ _ _ _ _ t m).of_call r hr).2.1⟩]
abbrev Above' := (PK × Watched) × Picked
def onwardAt (μ : Bytes → Bytes) (m : Above') (x : Call C S) (r : x.Reply) : Above' := ((m.1.1, m.1.2.next μ x r), m.2.next m.1.2 x r)
abbrev onward := onwardAt (C := C) (S := S) G.mu
/-- The records of the two layers agree with the memory and with the states below. -/
structure Tied (m : Above') (s : Memory S) (l : Late C S) (n : Noted S) : Prop where
  (key : m.1.1.encode = G.κ.table.pk.encode) (tracks : Tracks G.R G.N G.mu m.1.2 s) (notes : Graupel.Mirror.Notes m.1.2 m.2 s)
  mirror : G.Mirror n
  signed : ∀ W r ls i ct k, (l.sent (.z W r ls i ct) k).isSome → (k, waveOf G.N W, r, ls, i) ∈ m.1.2.closed
  named : ∀ τ z, n.1.2.picks τ = some z → ∃ (W : Content S) (k : Graupel.Party), W.rid G.N = τ.1 ∧ k ∈ W.hon G.R ∧
    l.content W.toFixed τ.2 k = some W ∧ z.take 64 = W.mu
  excused : ∀ τ ∈ n.1.2.locked, ∀ z, n.1.2.picks τ = some z → m.2.Excuses G.R m.1.2 (z.take 64) (take 48 (hashOf G.top z))
variable {G}
theorem sent_grows (p : Picked) (s) (x : Call C S) (r : x.Reply) : p.sent ⊆ (p.next s x r).sent := by
  cases x
  case steer => rcases r with _ | _ | _ <;> exact List.Subset.refl _
  case close => cases r; exacts [List.Subset.refl _, List.subset_append_right ..]
  all_goals exact List.Subset.refl _
theorem excuses_next {m : Above'} {mu ct} (x : Call C S) (r : x.Reply) (h : m.2.Excuses G.R m.1.2 mu ct) :
    (G.onward m x r).2.Excuses G.R (G.onward m x r).1.2 mu ct :=
  let ⟨d, a, b, c, e⟩ := h; ⟨d, sent_grows _ _ x r a, b, c, fun k u => (next_grows G.mu _ x r).2 (e k u)⟩
theorem Tied.step {m s} {t : Marked C S} (h : G.Tied m s t.1.2 t.2) {T : Up.Table E} (e : T.pk.encode = G.κ.table.pk.encode) (x)
    (opens : ∀ n i a W msg, s.tries n i = .marked a W msg → a.party ∈ W.hon G.R ∧ t.1.2.content W.toFixed a.i a.party = none)
    (close : ∀ n i a W ρ o ls l', s.tries n i = .told a W ρ o → ls i = some l' →
      t.1.2.Last G.R (a.onZ (added t.1.1 t.1.2.e) W ρ o ls) a.party → (∃ k, (t.2.2.1.2.1.t.stage (W.rid G.N, a.i)).live = some k ∧
        k.name = o.1) ∧ ∀ (W' : Content S) k, W'.rid G.N = W.rid G.N → k ∈ W'.hon G.R → t.1.2.content W'.toFixed a.i k = some W' → W' = W) :
    All G.HN (fun r t' => t'.1.1 = t.1.1 ∧ G.Tied (G.onward m x r.1) r.2 t'.1.2 t'.2) (answer G.R G.N T x s) t := by
  refine ((G.all_step e x s t h.mirror).and (P' := fun r t' => Step G.R G.N G.mu x s r.1 r.2 → t'.1.1 = t.1.1 ∧
    G.Tied (G.onward m x r.1) r.2 t'.1.2 t'.2) ?_).mono fun _ _ u => u.2 u.1
  have up (r) := (next_grows G.mu m.1.2 x r).2
  by_cases one : ∃ n i a W msg, x = .opens n i ∧ s.tries n i = .marked a W msg
  · obtain ⟨n, i, a, W, msg, rfl, tr⟩ := one
    obtain ⟨hon, fresh⟩ := opens n i a W msg tr
    rw [answer, tr]
    refine All.map ((G.all_opens a W msg t h.mirror).mono fun r t' ⟨a1, a2, a3, a4, a5⟩ st => ⟨a1, h.key, tracks_next h.tracks st,
      notes_next h.notes st, a2, fun W r ls i ct k v =>
        h.signed W r ls i ct k ((a4 W r ls i ct k v).resolve_right nofun), ?_, ?_⟩)
    · have old {W' : Content S} {j k} (u : t.1.2.content W'.toFixed j k = some W') : filled t.1.2 a W W'.toFixed j k = some W' := by
        by_cases e1 : W'.toFixed = W.toFixed <;> by_cases e2 : j = a.i <;> by_cases e3 : k = a.party <;> simp_all [filled]
      rcases a5 with ⟨b, c⟩ | ⟨c, b | ⟨-, p, b, d⟩⟩ <;> rw [b, c]
      · exact h.named
      · exact fun τ z u => let ⟨W', k, v1, v2, v3, v4⟩ := h.named τ z u; ⟨W', k, v1, v2, old v3, v4⟩
      intro τ z u
      by_cases e : τ = (W.rid G.N, a.i)
      · subst e; rw [update_self] at u
        exact ⟨W, a.party, rfl, hon, by simp [filled], (d z u).trans (h.tracks.marked n i a W msg tr).symm⟩
      · rw [update_of_ne e] at u
        exact let ⟨W', k, v1, v2, v3, v4⟩ := h.named τ z u; ⟨W', k, v1, v2, old v3, v4⟩
    · intro τ l z u
      rw [a3] at l
      refine h.excused τ l z ?_
      rcases a5 with ⟨b, -⟩ | ⟨-, b | ⟨new, p, b, -⟩⟩ <;> rw [b] at u
      exacts [u, u, (update_of_ne (fun e : τ = (W.rid G.N, a.i) => h.mirror.locked τ l (e.symm ▸ new)) ..).symm.trans u]
  by_cases two : ∃ n i ls a W ρ o l', x = .close n i ls ∧ s.tries n i = .told a W ρ o ∧ ls i = some l'
  · obtain ⟨n, i, ls, a, W, ρ, o, l', rfl, tr, L⟩ := two
    obtain ⟨-, rfl, -⟩ := h.tracks.wave n i a W (by rw [tr]; rfl)
    rw [answer, tr, L]
    refine All.map ((G.all_close a W ρ o ls l' t h.mirror).mono fun r t' ⟨a1, a2, a3, a4, a5, a6⟩ st => ?_)
    have mine : (a.party, waveOf G.N W, ρ, ls, a.i) ∈ (m.1.2.next G.mu (.close (C := C) (S := S) n a.i ls) (some r)).closed :=
      List.mem_append_left _ (by rw [h.tracks.closes tr]; exact List.mem_singleton_self _)
    refine ⟨a1, h.key, tracks_next h.tracks st, notes_next h.notes st, a2, fun W' r' ls' i ct k v => ?_, a3 ▸ a4 ▸ h.named,
      fun τ l z u => ?_⟩
    · rcases a5 _ _ _ _ _ _ v with v | v
      · exact up _ (h.signed _ _ _ _ _ _ v)
      · cases v; exact mine
    rw [a3] at u
    rcases a6 with b | ⟨last, b⟩
    · exact excuses_next _ _ (h.excused τ (b ▸ l) z u)
    rcases List.mem_cons.1 (b ▸ l) with rfl | l
    swap; · exact excuses_next _ _ (h.excused τ l z u)
    obtain ⟨⟨k, told, name⟩, same⟩ := close n a.i a W ρ o ls l' tr L last
    obtain ⟨z', p, q⟩ := h.mirror.picks _ k (Up.Stage.live_iff.1 told)
    obtain rfl : z = z' := Option.some.inj (u.symm.trans p)
    obtain ⟨W', j, v1, v2, v3, v4⟩ := h.named _ z u
    obtain rfl := same W' j v1 v2 v3
    refine ⟨((a.party, waveOf G.N W', ρ, ls, a.i), o.1), List.mem_append_left _ ?_, v4.symm, name ▸ q, fun j hj => ?_⟩
    · rw [(h.tracks.wave n a.i a W' (by rw [tr]; rfl)).1, h.notes.1 n a.i o (by rw [tr]; rfl), h.tracks.seeds n a.i ρ (by rw [tr]; rfl)]
      exact List.mem_singleton_self _
    · by_cases e : j = a.party
      exacts [e ▸ mine, up _ (h.signed _ _ _ _ _ _ (last j (mem_erase.2 ⟨e, hj⟩)))]
  refine (G.plain (does_less (answer_step G.R G.N _ _ e x s) ?_) t h.mirror).mono fun r t' ⟨_, a1, ⟨a2, a3, a4⟩, a5, a6⟩ st =>
    ⟨a1, h.key, tracks_next h.tracks st, notes_next h.notes st, a2, fun W r ls i ct k v => up _ (h.signed W r ls i ct k
      ((a6 W r ls i ct k v).resolve_right nofun)), a3 ▸ a5 ▸ h.named, fun τ l z u => excuses_next _ _ (h.excused τ (a4 ▸ l) z (a3 ▸ u))⟩
  rintro (y | y) c
  swap; · trivial
  cases y <;> try trivial
  · obtain ⟨n, i, rfl, c⟩ := c; exact one ⟨_, _, _, _, _, rfl, c⟩
  · obtain ⟨n, i, rfl, c, d⟩ := c; exact two ⟨_, _, _, _, _, _, _, _, rfl, c, d⟩

/-! ## What the invariant of the join gives -/
variable {s : Memory S} {w : World C S}
theorem Inv.opening (z : G.Inv s w) (n i a W msg) (T : s.tries n i = .marked a W msg) :
    a.party ∈ W.hon G.R ∧ w.content W.toFixed a.i a.party = none := by
  obtain ⟨rfl, rfl, hold, -⟩ := show G.Trying s w n i (.marked ..) from T ▸ z.ran.tries n i
  have low : (s.tries a.run a.i).rank < 3 := by rw [T]; exact (by decide : 2 < 3)
  refine ⟨(z.due (x := .w W.toFixed a.i) hold low).1, ?_⟩
  rcases o : w.content W.toFixed a.i a.party with _ | W'
  · rfl
  · simpa [z.unsent (x := .w W.toFixed a.i) hold low] using (z.padded.content _ _ _ _ o).1
theorem Inv.closing (nm : Names) (z : G.Inv s w) (n i a W ρ o ls l') (T : s.tries n i = .told a W ρ o) (L : ls i = some l')
    (l : w.Last G.R (a.onZ G.T W ρ o ls) a.party) : (∃ k, (w.t.stage (W.rid G.N, a.i)).live = some k ∧ k.name = o.1) ∧
      ∀ (W' : Content S) k, W'.rid G.N = W.rid G.N → k ∈ W'.hon G.R → w.content W'.toFixed a.i k = some W' → W' = W := by
  obtain ⟨rfl, rfl, sh, st, tl⟩ := show G.Trying s w n i (.told ..) from T ▸ z.ran.tries n i
  have hold := z.holds sh
  have low : (s.tries a.run a.i).rank < 6 := by rw [T]; exact (by decide : 5 < 6)
  have d := z.due (x := a.onZ G.T W ρ o ls) hold low
  have f (k) (u : k ∈ W.hon G.R) : w.content W.toFixed a.i k = some W := by
    by_cases t : k = a.party
    · exact t ▸ sh.2.1
    · obtain ⟨_, _, _, -, -, b', o', _, h1, -⟩ := z.other l (mem_erase.2 ⟨t, u⟩)
      exact h1.2.1
  have asked {B : Fixed S} {k W'} (u : w.content B a.i k = some W') : Input.w B a.i ∈ w.asked := by
    obtain ⟨⟨_, _⟩, e⟩ := Option.isSome_iff_exists.1 (z.padded.content _ _ _ _ u).1
    exact (z.padded.sent _ _ _ _ e).1
  refine ⟨?_, fun W' k rid hk u => ?_⟩
  · have := z.boxed.staged W a.i ⟨_, d.1⟩ f
    rcases e : w.t.stage (W.rid G.N, a.i) with _ | h | h | _ <;> rw [e] at this
    exacts [this.elim, ⟨h, rfl, (congrArg Prod.fst (this.1.member sh d.1 st).2.1).symm⟩,
      ⟨h, rfl, (congrArg Prod.fst (this.1.member sh d.1 st).2.1).symm⟩,
      this.elim (fun u => nomatch u.same st) fun u => (z.not_all hold low u).elim]
  · obtain e | e := nm E S G.N (.w W'.toFixed a.i) (.w W.toFixed a.i) (by simp only [Input.name, rid])
    swap; · exact (z.alive.1 _ (asked u) _ (asked sh.2.1) e).elim
    have e := (Input.w.inj e).1
    exact Option.some.inj (u.symm.trans (e ▸ f k (e ▸ hk :)))

/-! ## The simulation at a fixed table -/
variable (G) (H : ℕ)
def leftTop (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) :=
  (leftGame R N g H (fun a _ _ => a) valid).under (OneMore.marking R C) fun e => e.elim
def notedGame (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) := ((guardBox H valid R g).under
  (toHanded R N C Sign.Output) fun z => g (.inr (.inr z))).under (Reductions.control R N C Sign.Output) fun e => e.elim
def rightTop (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) := (notedGame H R N g).under (OneMore.marking R C) fun e => e.elim
theorem step_noted (x T s t F) : avg ((notedGame H G.R G.N G.g).host x ((T, s), t)) F =
    Hop.val G.HN (fun r t => F (r.1, (T, r.2), t)) (answer G.R G.N (added T (s.e.getD 0)) x s) t := by
  have e : Up.beside (fun e : Empty => e.elim) ((guardBox H valid G.R G.g).under (toHanded G.R G.N C Sign.Output)
      fun z => G.g (.inr (.inr z))).host = G.HN := by
    funext y t
    rcases y with x | e
    swap; · exact e.elim
    refine Sign.Once.pmf_ext fun F => (avg_under ..).trans ((Hyb.val_map ..).trans ?_)
    rw [show (guardBox H valid G.R G.g).host = G.noting from funext₂ (G.guard_host H _)]
    exact (Hyb.avg_map (lawWith G.PN (imitating G.R G.N t.1.1 x t.1.2) t.2) (fun r => (r.1.1, (t.1.1, r.1.2), r.2)) F).symm
  exact (avg_under ..).trans ((Hyb.val_map ..).trans (congrArg (Hop.val · _ _ _) e))
theorem reads_noted (z : Sign.Top) (F t) : Hop.val G.HN F (asking z) t = F (G.top z) t := by
  obtain ⟨⟨T, l⟩, n, s⟩ := t
  have e : G.PR (.inl (.sum (.ora z) 0 0)) s = .pure (G.top z, s) := Sign.Once.pmf_ext fun F =>
    ((val_call G.PR (Sum.inl (Held.Ask.sum (.ora z) 0 0)) (fun a t => F (a, t)) s).symm.trans (G.ora_any ..)).trans (avg_pure ..).symm
  refine (val_call G.HN (Sum.inl (Op.ora (.inl z))) ..).trans ((Hyb.avg_map ..).trans ((Hyb.val_map G.PN (fun (r : z.Ans E × Late C S) t => F r.1 ((T, r.2), t)) _ (·, l) _).trans
    ((val_call G.PN (Sum.inl (Held.Ask.sum (.ora z) 0 0)) ..).trans ((Hyb.avg_map ..).trans ?_))))
  rw [e, avg_pure]; rfl
section
variable {G} {M : Up.Fix (Up.Given S) (Call.Reply (C := C) (S := S)) Sign.Output}
  (reads : ∀ z s F, avg (M.host (.ora (.inl z)) s) F = F (G.top z, s)) {m : Above'} {μ : Bytes → Bytes} (key : μ = muOf (hashOf G.top) m.1.1)
include reads key
theorem yields_mu {δ : Type} (F : δ → M.σ → ℝ≥0∞) (s msg) :
    Yields (Hop.val (Up.beside (fun e : Empty => e.elim) M.host) F · s) (muBelow m.1.1 msg) (μ msg) :=
  key ▸ Sign.yields_digest (ev := (Hop.val (Up.beside (fun e : Empty => e.elim) M.host) F · s)) (v := hashOf G.top) (hash := hashing fun z =>
    call (R := Two (Call.Reply (C := C) (S := S)) Nothing) (Sum.inl (Call.ora (.inl z)))) (fun y k => (val_ask ..).trans (reads ..)) m.1.1 msg
theorem marking_host (x s F) : avg ((M.under (OneMore.marking G.R C) fun e => e.elim).host x (m, s)) F =
    avg (M.host x s) fun r => F (r.1, onwardAt μ m x r.1, r.2) := by
  refine (avg_under ..).trans ((Hyb.val_map ..).trans ((val_bind ..).trans ((val_call _ (Sum.inl x) ..).trans (congrArg _ (funext fun r =>
    (Hyb.val_map ..).trans ?_)))))
  obtain u | ⟨msg, u, v⟩ := m.1.2.after_eq μ m.1.1 x r.1 <;> rw [u]
  · exact val_pure ..
  · rw [onwardAt, v]; exact (Hyb.val_map ..).trans (val_yields (yields_mu reads key _ _ _))
theorem marking_fin (o s) : (M.under (OneMore.marking G.R C) fun e => e.elim).fin o (m, s) =
    M.fin (o.bind fun f => if m.2.Excuses G.R m.1.2 (μ f.1) f.2.ct then none else some f) s := by
  cases o
  exacts [val_pure .., (Hyb.val_map ..).trans (val_yields (yields_mu reads key _ _ _))]
end
theorem Tied.mu {G : Ground C S} {m s l n} (h : G.Tied m s l n) : G.mu = muOf (hashOf G.top) m.1.1 :=
  funext fun _ => by rw [Ground.mu, muOf, muOf, h.key]
theorem reads_leftGame (z s F) : avg ((leftGame G.R G.N G.g H (fun a _ _ => a) valid).host (.ora (.inl z)) s) F =
    F (G.top z, s) := (step_left H _ _ G ..).trans ((Hyb.val_map ..).trans (G.reads_left ..))
theorem reads_notedGame (z s F) : avg ((notedGame H G.R G.N G.g).host (.ora (.inl z)) s) F = F (G.top z, s) :=
  (G.step_noted H ..).trans ((Hyb.val_map ..).trans (G.reads_noted ..))
theorem verdict_valid (o κ) (d : Store S) (l) : verdict G.R G.g (fun a _ _ => a) valid o κ d l true =
    if ∃ f ∈ o, Sign.Valid (hashOf G.top) κ.table.pk f then 1 else 0 := by
  rw [verdict, show valid o κ.table.pk l = Up.forges κ.table call o [] by cases o <;> rfl,
    (Up.yields_forges (Yields.call G.top) κ.table o []).fixed, PMF.pure_apply]
  cases o <;> simp [Sign.forgesOf]
theorem noted_fin (f T s) (l : Up.Table E × Late C S) (pk γ) (t : Summed S) : (notedGame H G.R G.N G.g).fin (some f) ((T, s), l, (pk, γ), t) =
    (holding G.R G.g H (fun a _ _ => a) valid).fin (if ¬ γ.Spent (End.point (hashOf G.top) pk f) ∧
      Common.weight f.2.h ≤ 55 then some f else none) t := by
  show Hop.val _ _ (pure _) _ = _
  rw [val_pure]
  show Hop.val _ _ (pure _) _ = _
  rw [val_pure]
  refine (Hyb.val_map _ _ (recompute askHash pk f.1 f.2) _ t).trans ?_
  have hash {δ : Type} (F : δ → _ → ℝ≥0∞) (y) : Yields (Hop.val (Up.beside (fun e : Empty => e.elim)
      (holding G.R G.g H (fun a _ _ => a) valid).host) F · t) (askHash y) (hashOf G.top y) :=
    fun k => (val_bind ..).trans (G.reads_top H valid (.inl (.inl (.inl (.h y)))) _ _)
  refine (val_yields (Sign.yields_recompute (hash _) pk f.1 f.2)).trans ?_
  exact congrArg ((holding G.R G.g H (fun a _ _ => a) valid).fin · t) (if_congr Iff.rfl rfl rfl)
theorem noted_first (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (F) : avg (notedGame H R N g).first F =
    avg (fixed (tops g) (start E)) fun κ => avg (unif _) fun a =>
      let y := R.targets.shared (S.whole κ) a; let T := Up.Sums.tableOf (tops g) κ.table.toPublic
      F ((T.toPublic, y.1), (T, empty none), (T, early 0), (T.pk, .start), (κ, .start, y.2), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((first_under ..).trans
    ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ?_)))))
  refine (val_bind ..).trans ((val_via (fun _ _ => law_side ..) ..).trans (congrArg _ (funext fun κ => ?_)))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => (val_pure ..).trans ?_)))
  let G : Ground C S := ⟨R, N, g, κ, 0⟩
  have read (z : Sign.Top) (s) (F : z.Ans E → _ → ℝ≥0∞) : Hop.val (Up.beside G.own (guardBox H valid R g).host) F
      (call (Sum.inl (Held.Ask.sum (.ora z) 0 0))) s = F (tops g z) s :=
    (val_call _ (Sum.inl (Held.Ask.sum (.ora z) 0 0)) ..).trans ((avg_under ..).trans ((val_bind ..).trans
      ((G.reads_top H _ z ..).trans ((Hyb.val_map ..).trans (val_pure ..)))))
  refine (Hyb.val_map ..).trans ((G.reads_top H valid (.inr (.a κ.table.rho)) _ _).trans ?_)
  exact (val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans
    ((val_pure ..).trans (val_pure ..)))))))
theorem top_last {m s l n} (h : G.Tied m s l n) (o : Sign.Output) (few : ∀ f ∈ o, Common.weight f.2.h ≤ 55) (b k W P T)
    (nd : n.2.2.Nodup) : (leftTop H G.R G.N G.g).fin o (m, (T, s), ((G.κ, (⟨n.2.1.2.1.e, b, n.2.1.2.1.lists, k⟩, n.2.1.2.2), W), P)) ≤
      (rightTop H G.R G.N G.g).fin o (m, (T, s), (T, l), n) := by
  refine (marking_fin (G.reads_leftGame H) h.mu ..).trans_le (le_of_le_of_eq ?_ (marking_fin (G.reads_notedGame H) h.mu ..).symm)
  obtain ⟨⟨pk, γ⟩, ⟨κ, d⟩, rd⟩ := n
  obtain rfl : κ = G.κ := h.mirror.keys
  obtain rfl : pk = G.κ.table.pk := h.mirror.key
  refine (val_pure ..).trans_le ((left_fin ..).trans_le ?_)
  rw [verdict_valid]
  split_ifs with c v
  rotate_left
  · exact zero_le
  · exact zero_le
  obtain ⟨f, hf, v⟩ := v
  obtain ⟨f', rfl, hf'⟩ := Option.bind_eq_some_iff.1 hf
  split_ifs at hf' with ex
  cases hf'
  dsimp only at hf v
  rw [hf]
  have free : ¬ γ.Spent (End.point (hashOf G.top) G.κ.table.pk f) := fun ⟨τ, a, b⟩ => ex (by
    have := h.excused τ a _ b
    rwa [End.point, ← v.2, List.take_left' (Hops.Core.length_muOf ..)] at this)
  refine le_of_le_of_eq ?_ (G.noted_fin H f T s (T, l) _ γ _).symm
  rw [if_pos ⟨free, few f rfl⟩]
  refine le_of_le_of_eq ?_ ((val_pure ..).symm.trans (right_fin G.R G.N G.g H (fun a _ _ => a) valid (some f, [])
    ((T, l), (G.κ, d), rd))).symm
  rw [if_pos ⟨⟨c.1.1, c.1.2.1⟩, nd⟩, verdict_valid, if_pos ⟨f, rfl, v⟩]
theorem tied_start (κ : Up.Keys E) (R N) (g : (z : Cells C E) → z.Ans S) (e d) : Tied ⟨R, N, g, κ, e⟩
    ((LastMessage.key κ.table.rho κ.table.T, begun), ⟨fun _ _ => none, []⟩) (empty none) (early 0)
    ((κ.table.pk, .start), (κ, .start, d), []) :=
  ⟨rfl, tracks_start .., ⟨nofun, nofun⟩, ⟨rfl, rfl, le_rfl, nofun, nofun⟩, nofun, nofun, nofun⟩
theorem Tied.errors {R N} {g : (z : Cells C E) → z.Ans S} {κ e e' m s l n} (h : Tied ⟨R, N, g, κ, e⟩ m s l n) :
    Tied ⟨R, N, g, κ, e'⟩ m s l n :=
  ⟨h.key, h.tracks, h.notes, ⟨h.mirror.keys, h.mirror.key, h.mirror.count, h.mirror.picks, h.mirror.locked⟩, h.signed, h.named, h.excused⟩
theorem top_le (R : Rosters S) (N : Links S) (g : (z : Cells C E) → z.Ans S) (nm : Names) (A)
    (few : ∀ i, Leaves (fun o : Sign.Output => ∀ f ∈ o, Common.weight f.2.h ≤ 55) (A i)) :
    (leftTop H R N g).worth A ≤ (rightTop H R N g).worth A := by
  let M : Up.Fix (Up.Given S) (Call.Reply (C := C) (S := S)) Sign.Output := { leftTop H R N g with
    fin := fun o s => if ∀ f ∈ o, Common.weight f.2.h ≤ 55 then (leftTop H R N g).fin o s else 0 }
  refine le_trans (avg_le_avg fun y _ => End.val_leaves (f' := M.fin) (fun o s u => (if_pos u).ge) (few _) _) ?_
  refine Up.Fix.le M (rightTop H R N g) (fun L L' => ∃ (κ : Up.Keys E) (m : Above') (γ : PK × Tally),
    (∃ a, let d := (R.targets.shared (S.whole κ) a).2
      L = (m, (κ.table, empty none), left₀ κ d) ∧ L' = (m, (κ.table, empty none), (κ.table, early 0), γ, (κ, .start, d), []) ∧
      Tied ⟨R, N, g, κ, 0⟩ m (empty none) (early 0) (γ, (κ, .start, d), [])) ∨
    ∃ e s w, let G : Ground C S := ⟨R, N, g, κ, e⟩; L = (m, (κ.table, s), G.left w) ∧
      L' = (m, (κ.table, s), (κ.table, w.toLate), γ, (G.right w).2) ∧ G.Inv s w ∧ G.Tied m s w.toLate (γ, (G.right w).2))
    (fun L => Dead R N L.2.2 ∨ C.tries < (Wide.opened N L.2.1.2.log).ncard)
    ?_ ?_ ?_ ?_ ?_ A
  · rintro x ⟨m, s⟩ d r hr
    let G : Ground C S := ⟨R, N, g, s.2.1.1, 0⟩
    rw [show M.host x (m, s) = ((leftGame R N g H (fun a _ _ => a) valid).host x s).map
      (fun r => (r.1, onwardAt _ m x r.1, r.2)) from Sign.Once.pmf_ext fun F =>
        (marking_host (G.reads_leftGame H) rfl x s F).trans (Hyb.avg_map ..).symm] at hr
    obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr'
    have := kept_law (H := G.HL) (P := fun t => Dead R N s.2 → Dead R N t) (P' := fun r => s.1.2.log ⊆ r.2.2.log)
      (fun y t e r m d => G.stay y t (e d) r m) (Commit.leaves_then (answer_log R N _ x s.1.2) fun _ k => k) s.2 id u mu
    exact d.imp this.1 fun l => l.trans_le (Set.ncard_le_ncard (fun _ ⟨e, m, v⟩ => ⟨e, this.2 m, v⟩) (Set.toFinite _))
  · rintro o ⟨m, s⟩ d
    refine (ite_eq_right_iff.2 fun _ => (marking_fin (reads_leftGame ⟨R, N, g, s.2.1.1, 0⟩ H) rfl ..).trans ?_)
    exact (val_pure ..).trans ((left_fin ..).trans (if_neg fun c => d.elim c.2 c.1.2.2.not_gt))
  · intro F F' le _
    refine ((first_under ..).trans (left_first ..)).trans_le (le_of_le_of_eq ?_ ((first_under ..).trans (noted_first ..)).symm)
    refine avg_le_avg fun κ mκ => avg_le_avg fun a _ => ?_
    simp only [start_table g mκ]
    refine ((Hyb.val_map ..).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_ ((Hyb.val_map ..).trans (val_pure ..)).symm)
    exact le _ _ _ ⟨κ, _, (κ.table.pk, .start), .inl ⟨a, rfl, rfl, tied_start ..⟩⟩
  · rintro x _ _ F F' ⟨κ, m, γ, ⟨a, rfl, rfl, tie⟩ | ⟨e, s, w, rfl, rfl, z, tie⟩⟩ le zero
    · let G : Ground C S := ⟨R, N, g, κ, 0⟩
      refine ((marking_host (G.reads_leftGame H) tie.mu ..).trans (step_left H _ _ G ..)).trans_le (le_of_le_of_eq ?_
        ((marking_host (G.reads_notedGame H) tie.mu ..).trans (G.step_noted H ..)).symm)
      refine le_trans (before G _ x (F' := fun r t => ⨅ γ', ⨅ _ : G.Tied (G.onward m x r.1) r.2 t.1.2 (γ', t.2),
        F' (r.1, G.onward m x r.1, (κ.table, r.2), t.1, γ', t.2)) (fun r => le_iInf₂ fun γ' u => le _ _ _ ⟨κ, _, γ', .inl ⟨a, rfl, rfl, u⟩⟩)
        (fun r e => le_iInf₂ fun γ' u => le _ _ _ ⟨κ, _, γ', .inr ⟨e, _, _, rfl, rfl, inv_start ⟨R, N, g, κ, e⟩ _ a, u.errors⟩⟩) _) ?_
      exact val_le_proj (s := ((κ.table, early 0), γ, (κ, .start, _), [])) bare G.hn_proj
        ((tie.step (t := ((κ.table, early 0), γ, (κ, .start, _), [])) (T := added κ.table 0) rfl x
          (fun _ _ _ _ _ e => nomatch e) fun _ _ _ _ _ _ _ _ e => nomatch e).mono fun r t u => iInf₂_le t.2.1 u.2)
    let G : Ground C S := ⟨R, N, g, κ, e⟩
    refine ((marking_host (G.reads_leftGame H) tie.mu ..).trans (step_left H _ _ G ..)).trans_le (le_of_le_of_eq ?_
      ((marking_host (G.reads_notedGame H) tie.mu ..).trans (G.step_noted H ..)).symm)
    rw [z.ran.errors]
    refine le_trans (kept nm z x _ (fun r t => ⨅ γ', ⨅ _ : G.Tied (G.onward m x r.1) r.2 t.1.2 (γ', t.2),
      F' (r.1, G.onward m x r.1, (κ.table, r.2), t.1, γ', t.2)) (fun r w' p => ?_) fun r t d => ?_) ?_
    · by_cases a : G.Alive r.2 w'
      · exact le_iInf₂ fun γ' u => le _ _ _ ⟨κ, _, γ', .inr ⟨e, r.2, w', rfl, rfl, p a, u⟩⟩
      · refine (zero _ _ ?_).trans_le zero_le
        by_contra n
        simp only [Dead, not_or, not_not, not_lt] at n
        exact a ⟨n.1.2, n.1.1, n.2⟩
    · exact zero _ _ (.inl d)
    · refine val_le_proj (s := ((κ.table, w.toLate), γ, (G.right w).2)) bare G.hn_proj ((tie.step (t := ((κ.table, w.toLate), γ,
        (G.right w).2)) (T := G.T) rfl x z.opening fun n i a W ρ o ls l' tr L l => z.closing nm n i a W ρ o ls l' tr L ?_).mono
        fun r t u => iInf₂_le t.2.1 u.2)
      exact (show w.e = e from z.stored.1) ▸ l
  · rintro o _ _ ⟨κ, m, γ, ⟨a, rfl, rfl, tie⟩ | ⟨e, s, w, rfl, rfl, z, tie⟩⟩ <;> refine ite_le_of ?_
    · exact fun few => top_last _ H tie o few _ _ _ _ _ .nil
    · exact fun few => top_last _ H tie o few _ _ _ _ _ z.drawn.once
variable (C) in
def notedPart (R : Rosters S) (N : Links S) : Up.Part ((toHanded R N C Sign.Output).comp ((OneMore.guard C S).comp
    ((holders R C H (fun a _ _ => a) valid).comp (once Draws.dist false)))) (Cells.law (C := C) S) :=
  ⟨Sum.elim (.inr ∘ .inr) (Sum.elim Empty.elim (Sum.elim (.inr ∘ .inl) .inl)),
    fun | .inl _ => id | .inr (.inl e) => e.elim | .inr (.inr (.inl _)) => id | .inr (.inr (.inr _)) => id, by
    rintro (a | a | a | a) (b | b | b | b) h <;> first | exact a.elim | exact b.elim | (cases h <;> rfl),
    fun | .inl _ => PMF.map_id _ | .inr (.inl e) => e.elim | .inr (.inr (.inl _)) => PMF.map_id _ | .inr (.inr (.inr _)) => PMF.map_id _⟩
end Graupel.Proof.Two.Whole.Wide.Ground
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.Proof.Hops.Tool Graupel.OneMore in
theorem Graupel.Marked.agrees : Graupel.Marked.Agrees := fun nm C H E S R N A _ few => by
  have := @Ground.cells_countable E S C
  have : IsEmpty (Reductions.control R N C Sign.Output).Z := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (OneMore.marking R C).Z := inferInstanceAs (IsEmpty Empty)
  dsimp only
  simp only [← chance_comp]
  refine compare' (((Ground.leftPart C R N H _ _).bare _).bare _) (((Ground.notedPart C H R N).bare _).bare _) A A fun g => ?_
  have none {W : Empty → Type} (f : (e : Empty) → W e) : f = fun e => e.elim := funext fun e => e.elim
  convert Ground.top_le H R N g nm A few using 2
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·)
      ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _) (congrArg _ (none _)))) (none _))) (none _))
  · exact (fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·)
      ((fix_comp ..).trans (congrArg (Up.Fix.under · _ _) ((fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·)
      (fix_comp ..) (none _))))) (none _))) (none _))
