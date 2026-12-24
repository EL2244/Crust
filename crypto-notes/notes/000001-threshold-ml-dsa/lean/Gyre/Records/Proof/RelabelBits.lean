import Gyre.Records.Proof.RelabelDrive
import Gyre.Records.Proof.Seeded
/-! # Parts of a dealing -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask rowsOf dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq} {m : Mem p π} {f : Full p π} {T U : Big p π} {u : Full p π × Big p π}

theorem rows_tr {s : Shadow p π} {job a} (h : trTask s job = some a) (M) : rowsOf (a, M) = Batch.rows (job, M) := by
  simp only [Batch.rows, rowsOf, trTask_rows h]; rfl
theorem spread_inlay {r : ℕ} (hr : r ≤ p.rows) (hp : p.rows ≤ 2 ^ 24) (v : Rows p Fq) (w : Long) : spread r (inlay r v w) = trim r v := by
  funext t
  have := t.isLt
  simp only [spread, trim, nth, inlay]
  split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp only; omega))
theorem closing_eq {x : Proc p π} (ok : x.job.com.Ok) {M : Members p} (sub : ∀ l, (M l).isSome → l ∈ x.job.com.members)
    (hM : x.job.com.f + 1 ≤ #{i | (M i).isSome}) (n e links coins κ u) :
    closing enc keys n x M e links coins κ (fun l => trim (Batch.rows (x.job, M)) (streamsOf (dealt ω x.job.com n) (x.job, M) x.party u l)) =
      publish enc x M e links (keys n) coins (fun t => x.job.com.at (trim (Batch.rows (x.job, M)) (dealt ω x.job.com n) t) x.party) κ
        (gaps (x.job, M) x.party u) (fun w => ask (.deal (x.job, M) x.party w))
        fun γ => (header (Batch.rows (x.job, M)) (dealt ω x.job.com n) γ).sigma := by
  have : (fun t => through x.job.com M x.party fun l => trim (Batch.rows (x.job, M)) (streamsOf (dealt ω x.job.com n) (x.job, M) x.party u l) t) =
      trim (Batch.rows (x.job, M)) (dealt ω x.job.com n) := funext fun t => through_eq ok sub hM _ (Committee.cut_trim_dealt ..) fun l hl => by
    simp only [trim, streamsOf, gaps, if_pos hl, Pi.zero_apply]; split_ifs <;> simp [Committee.at]
  unfold closing
  dsimp only
  simp only [congrFun this]
  congr 1
  · funext l t; simp only [trim, streamsOf, gaps]; split_ifs <;> simp [Committee.at, trim, *]
  · funext γ k; simp only [header]; congr 1; funext t; simp only [trim]; split_ifs <;> rfl
theorem dealer_dealt {s : State p π} {n : ℕ} {x y : Proc p π} {M e} (hx : s.procs[n]? = some x) (h0 : x.members = none)
    (hM : M x.party = some n) (h1 : y.party = x.party) (h2 : y.job = x.job) (h3 : y.members = some (M, e)) (sid : Batch p π) (i : Party p) :
    State.dealer { s with procs := s.procs.set n y } sid i = if sid = (x.job, M) ∧ i = x.party then some (n, y) else s.dealer sid i := by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  split
  · next c =>
    obtain ⟨rfl, rfl⟩ := c
    exact (dealer_iff (w := (n, y))).2 ⟨hM, List.getElem?_set_self lt, h1, h2, by rw [h3]; rfl⟩
  · next c =>
    unfold State.dealer
    cases e : sid.2 i with
    | none => rfl
    | some k =>
      by_cases hk : n = k
      · subst hk
        simp only [Option.bind_some, List.getElem?_set_self lt, hx, Option.filter_some, h0, h1, h2, h3]
        rw [if_neg, if_neg (by simp)]
        simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq]
        exact fun ⟨a, b, d⟩ => c ⟨Prod.ext b.symm d.symm, a.symm⟩
      · simp only [Option.bind_some, List.getElem?_set_ne hk]
def Mute : Service p.N π ⊕ In p π → Prop | .inl (.verify ..) | .inl (.link ..) | .inl (.wrap ..) => True | _ => False
theorem admit_mute {ans} (σ n x M e a b coins) : Path Mute ans (fun _ => True) (checkList enc σ n x M e a b coins) :=
  (Path.weak (path_checkList (S := fun _ => True) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) ..) fun y _ _ => by
    rcases y with y | y
    · cases y <;> first | trivial | exact fun _ => .inr trivial
    · trivial).imp fun _ _ => trivial
theorem hostL_use (x : Service p.N π) (t) : hostL g keys z m (.inl x) t =
    (Env.closed.law (service p.C True True z x t.1)).map fun a => (a.1, a.2, t.2) := by
  rw [hostL, serving, service_closed, LL_closed, PMF.map_comp]; rfl
theorem RR_use (x : Service p.N π) : RR g (codeHost z wd ω gf (.inl x)) u = (Env.closed.law (service p.C True True z x u.1.shadow.book)).map
    fun a => (a.1, { u.1 with shadow := { u.1.shadow with book := a.2 } }, u.2) := by
  rw [codeHost, RR_congr (c' := fun s => (fun y => (y.1, { s with book := y.2 })) <$> closed (service p.C True True z x u.1.shadow.book))
    (by rw [service_closed]), RR_closed]
variable {s s' : Shadow p π} {l l' l₀ : List (In p π)}
theorem Tables'.adds (h : Tables' g wd keys s l T U) {κ} (w : Adds s s' {κ}) (hl : ∀ x ∈ l, x ∈ l')
    (h0 : ∀ a, U (.inl a) ≠ none → κ ∉ (a.elim id id).names) : Tables' g wd keys s' l' T U :=
  let ⟨ρ, h1, h2, h3, h4⟩ := h
  ⟨ρ, fun a b e => (h1 a b e).imp_left (.wider w.1), h2, h3, fun a u => (h4 a u).imp (hl _) fun k n =>
    ((k n).adds w).resolve_right fun ⟨_, c, d⟩ => h0 a u (c ▸ d)⟩
theorem Tables'.fresh [Countable π.kem.EK] (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {sid a j} (e : trSid s sid = some a)
    (hj : j ∉ p.C) (d : s.dealer sid j = none) :
    U (.inr (.inl (a, .inl (j, none)))) = none ∧ ∀ w, T (.inl (.inl (.deal sid j w))) = U (.inl (.inl (.deal sid j w))) := by
  obtain ⟨ρ, h1, h2, h3, -⟩ := h
  refine ⟨by_contra fun c => ?_, fun w => h3 _ ?_⟩
  · obtain ⟨a', b, c, e'⟩ := h2 _ c
    have := (h1 _ _ c).1
    cases this <;> simp only [Cell, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true, false_and, exists_false] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rename_i k1 _ k3
    obtain rfl := sid_inj L short e k1
    obtain ⟨x, hx, -⟩ := k3; rw [d] at hx; cases hx
  · cases c : ρ (.inl (.deal sid j w)) with
    | none => rfl
    | some b =>
      cases (h1 _ _ c).1 with
      | corrupt _ k => exact absurd k hj
      | honest _ _ k => obtain ⟨x, hx, -⟩ := k; rw [d] at hx; cases hx
def wiring (x : Proc p π) (M : Members p) (links : Party p → Option (Bool × π.kem.CT × Key)) (k : Party p → Key) (κ : Party p → Digest)
    (item : Party p → Rows p Fq) : Code p π (Wires p π) :=
  each p.N fun l => (links l).elim (pure none) fun e =>
    (fun m => some ⟨e.1, e.2.1, m, κ l, item l⟩) <$> masked e.1 e.2 (x.job, M) x.party l (κ l) (k l)
def wired (g : Whole p π) (z : Seeds p.N π) (x : Proc p π) (M : Members p) (links : Party p → Option (Bool × π.kem.CT × Key)) (k : Party p → Key)
    (κ : Party p → Digest) (item : Party p → Rows p Fq) : Wires p π := fun l => (links l).map fun e =>
  ⟨e.1, e.2.1, k l + if e.1 = false ∧ secret z (x.job.record.keys l) e.2.1 = some e.2.2 then
    gPriv g (.mask e.1 e.2.2 e.2.1 (x.job, M) x.party l (κ l)) else gPub g (.mask e.1 e.2.2 e.2.1 (x.job, M) x.party l (κ l)), κ l, item l⟩
def Masks : Service p.N π ⊕ In p π → Prop | .inr (.mask ..) => True | _ => False
def HeldC (g : Whole p π) (keys : ℕ → Party p → Key) (z : Seeds p.N π) : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inr x, r => HeldL g keys z x r | _, _ => True
theorem path_wiring (x : Proc p π) (M links k κ item) :
    Path Masks (HeldC g keys z) (· = wired g z x M links k κ item) (wiring x M links k κ item) := by
  refine (Path.each (P := fun l r => r = wired g z x M links k κ item l) fun l => ?_).imp fun _ h => funext h
  unfold wired
  cases links l with
  | none => rfl
  | some e => exact ⟨trivial, fun r h => by cases h; rfl⟩
theorem wiring_left (x : Proc p π) (M links k κ item t) : ∀ r ∈ (lawWith (hostL g keys z m) (wiring x M links k κ item) t).support,
    r.1 = wired g z x M links k κ item ∧ r.2 = t := Path.holds (Inv := (· = t)) (fun y t' hy e r hr => by
  obtain _ | y := y
  · exact hy.elim
  cases y <;> try exact hy.elim
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  simp only [serving, LL_map, look, true_or, true_and] at hy
  rw [LL_ite (by trivial), PMF.pure_map, PMF.mem_support_pure_iff] at hy
  subst hy; exact ⟨rfl, e⟩) (path_wiring (keys := keys) x M links k κ item) rfl
theorem wiring_right (keys : ℕ → Party p → Key) (x : Proc p π) (M links k κ item) : ∀ r ∈ (lawWith (fun x => RR g (codeHost z wd ω gf x)) (wiring x M links k κ item) u).support,
    r.1 = wired g z x M links k κ item ∧ r.2.2 = u.2 ∧ r.2.1.shadow = u.1.shadow ∧ r.2.1.clash = u.1.clash ∧ ∀ y ∈ u.1.loose, y ∈ r.2.1.loose :=
  Path.holds (Inv := fun v : Full p π × Big p π => v.2 = u.2 ∧ v.1.shadow = u.1.shadow ∧ v.1.clash = u.1.clash ∧ ∀ y ∈ u.1.loose, y ∈ v.1.loose)
    (fun y v hy e r hr => by
      obtain _ | y := y
      · exact hy.elim
      cases y <;> try exact hy.elim
      simp only [codeHost, trueRead, Records.read, true_and] at hr
      split at hr <;> rename_i c
      · rw [RR_hidden, host_flat (by trivial), PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr; exact ⟨(if_pos c).symm, e⟩
      · rw [RR_table, host_flat (by trivial), PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr; exact ⟨(if_neg c).symm, e.1, e.2.1, e.2.2.1, fun y h => List.mem_cons_of_mem _ (e.2.2.2 y h)⟩)
    (path_wiring (keys := keys) x M links k κ item) ⟨rfl, rfl, rfl, fun _ => id⟩
end Gyre.Records.Shape
