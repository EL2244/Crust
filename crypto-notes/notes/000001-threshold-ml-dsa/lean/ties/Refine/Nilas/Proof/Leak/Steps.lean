import Refine.Nilas.Statement.Leak
import Refine.Nilas.Proof.Game.Carry
/-! # The relay with leaks, under any host: early reads of a private table, and late draws -/
noncomputable section
namespace Refine.Nilas.Leaky
open Common Rust nilas Classical Function
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few forger mainTerms
open scoped ENNReal
variable {Y : Setting}

theorem once_each {Z V α : Type} {ν : Z → PMF V} : ∀ (n : ℕ) {q : Fin n → Prog Z (fun _ => V) α} {p} (A : ℕ → Set Z),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) → (∀ i, Once ν (q i) (p i) (A i.val)) → Once ν (each n q) (each n p) {z | ∃ i < n, z ∈ A i}
  | 0, _, _, _, _, _ => (Once.ret _).mono (Set.empty_subset _)
  | n + 1, _, _, A, d, h => ((h 0).bind (fun a => ((once_each n (fun i => A (i + 1)) (fun i j c => d _ _ (by omega))
      fun i => h i.succ).bind (fun _ => Once.ret _) (Set.disjoint_empty _))) (by
        rw [Set.union_empty, Set.disjoint_left]
        rintro z hz ⟨i, -, c⟩
        exact (d 0 (i + 1) (by omega)).notMem_of_mem_left hz c)).mono (by
          rw [Set.union_empty]; rintro z (c | ⟨i, l, c⟩)
          exacts [⟨0, by omega, c⟩, ⟨i + 1, by omega, c⟩])
theorem each_support {α : Type} : ∀ (n : ℕ) (p : Fin n → PMF α), ∀ v ∈ (each n p).support, ∀ i, v i ∈ (p i).support
  | 0, _, _, _, i => i.elim0
  | n + 1, p, v, hv, i => by
    obtain ⟨a, ha, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    obtain ⟨w, hw, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    cases (PMF.mem_support_pure_iff ..).1 hv
    exact Fin.cases ha (each_support n _ w hw) i

def reads (ℓ : ℕ) (c : Option ℕ → Option Fresh) (r : Note) (m : Nilas.Run Bytes Y.row.b) : Priv Draws := do
  let D ← (c none).elim (lot (ℓ, none) Y.shareFrom Y.shareBack (m.s, m.op)) pure
  let ns ← each r.made fun n => match r.nonces n.val, (m.nonces n.val).or ((r.spent.zip m.spent).lookup n.val) with
    | some seed, some e => (fun D => some (seed, D)) <$> (c (some n.val)).elim (lot (ℓ, some n.val) Y.nonceFrom Y.nonceBack (e.y, e.op)) pure
    | _, _ => pure none
  pure ((r.share, D), fun n => if h : n < r.made then ns ⟨n, h⟩ else none)
/-- The nonce has a lot and a value. -/
def Has (r : Note) (m : Nilas.Run Bytes Y.row.b) (n : ℕ) : Prop :=
  n < r.made ∧ (r.nonces n).isSome ∧ ((m.nonces n).or ((r.spent.zip m.spent).lookup n)).isSome
def Wanted (ℓ : ℕ) (c : Option ℕ → Option Fresh) (r : Note) (m : Nilas.Run Bytes Y.row.b) : Set Spot :=
  {z | z.1 = ℓ ∧ c z.2 = none ∧ ∀ n ∈ z.2, Has r m n}
theorem once_reads (ok : Y.Ok) (ℓ c r) (m : Nilas.Run Bytes Y.row.b) :
    Once (lotLaw Y) (reads ℓ c r m) (draws c r m) (Wanted ℓ c r m) := by
  have one {β : Type} {k : Option ℕ} {f : Fresh → β} {back v} (h : Once (lotLaw Y) (lot (ℓ, k) f back v) (back v) {(ℓ, k)}) :
      Once (lotLaw Y) ((c k).elim (lot (ℓ, k) f back v) pure) ((c k).elim (back v) PMF.pure) {z | z = (ℓ, k) ∧ c k = none} := by
    cases c k
    · rw [Option.elim_none, Option.elim_none]; exact h.mono fun _ a => ⟨a, rfl⟩
    · rw [Option.elim_some, Option.elim_some]; exact (Once.ret _).mono (Set.empty_subset _)
  refine ((one (once_lot (z := (ℓ, none)) rfl (fun _ => shareBack_eq ok) _)).bind (fun D => (once_each r.made
    (fun n => {z | (z = (ℓ, some n) ∧ c (some n) = none) ∧ Has r m n}) (fun i j c => Set.disjoint_left.2 fun z a b =>
      c (by simpa using a.1.1.symm.trans b.1.1)) fun n => ?_).bind (fun _ => Once.ret _) (Set.disjoint_empty _)) ?_).mono ?_
  · rcases e1 : r.nonces n.val with _ | seed <;> rcases e2 : (m.nonces n.val).or ((r.spent.zip m.spent).lookup n.val) with _ | e
    exacts [(Once.ret _).mono (Set.empty_subset _), (Once.ret _).mono (Set.empty_subset _), (Once.ret _).mono (Set.empty_subset _),
      ((one (once_lot (z := (ℓ, some n.val)) rfl (fun _ => nonceBack_eq ok) _)).map _).mono fun z a =>
        ⟨a, n.isLt, by rw [e1]; rfl, by rw [e2]; rfl⟩]
  · rw [Set.union_empty, Set.disjoint_left]; rintro _ ⟨rfl, -⟩ ⟨i, -, ⟨c, -⟩, -⟩; cases c
  · rw [Set.union_empty]; rintro _ (⟨rfl, a⟩ | ⟨i, -, ⟨rfl, a⟩, b⟩)
    exacts [⟨rfl, a, nofun⟩, ⟨rfl, a, fun _ e => Option.some.inj e ▸ b⟩]
theorem draws_has {c r} {m : Nilas.Run Bytes Y.row.b} {d} (hd : d ∈ (draws c r m).support) {n} (h : Has r m n) : d.2 n ≠ none := by
  obtain ⟨D, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  obtain ⟨ns, hn, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
  cases (PMF.mem_support_pure_iff ..).1 hd
  have := each_support _ _ ns hn ⟨n, h.1⟩
  obtain ⟨seed, e1⟩ := Option.isSome_iff_exists.1 h.2.1
  obtain ⟨e, e2⟩ := Option.isSome_iff_exists.1 h.2.2
  simp only [e1, e2] at this
  obtain ⟨D', -, k⟩ := (PMF.mem_support_map_iff ..).1 this
  simp only [dif_pos h.1, ← k]; nofun

abbrev Mine (Y : Setting) := List ((ℕ × Note) × Nilas.Run Bytes Y.row.b)
def readAll (b : Book) (l : Mine Y) : Priv (List Draws) := l.mapM fun x => reads x.1.1 (fun k => b.shown (x.1.1, k)) x.1.2 x.2
def drawAll (b : Book) (l : Mine Y) : PMF (List Draws) := l.mapM fun x => draws (fun k => b.shown (x.1.1, k)) x.1.2 x.2
def Book.struck (b : Book) (p : ℕ) (l : Mine Y) (ds : List Draws) : Book :=
  Book.noting { b with notes := { b.notes with corrupt := p :: b.notes.corrupt } } ((l.map (·.1.1)).zip ds)
variable {σ : Type} (h : (x : Nilas.Leak.Call Y.P Y.I) → σ → PMF (Nilas.Leak.Reply Y.P Y.I x × σ))
def lateL (x : Move Y) (u : Book × σ) : PMF (Reply x × Book × σ) := (lawWith h (relay x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
def readL : (x : Move Y) → Book × Tab × σ → PMF (Reply x × Book × Tab × σ)
  | .inl (.corrupt p), u => (h (.inl (.corrupt p)) u.2.2).bind fun r => match r.1 with
    | some v => (lawWith (read (lotLaw Y)) (readAll u.1 ((u.1.notes.runsOf p).zip v.2)) u.2.1).map fun w =>
        (some ({ v.1 with lasting := u.1.lasting.getD p 0 }, coinsOf p u.1.notes.coins, w.1),
          u.1.struck p ((u.1.notes.runsOf p).zip v.2) w.1, w.2, r.2)
    | none => PMF.pure (none, u.1, u.2.1, r.2)
  | .inr ℓ, u => (h (.inr ℓ) u.2.2).bind fun r => match r.1, u.1.notes.runs ℓ with
    | some m, some y => (lawWith (read (lotLaw Y)) (reads ℓ (fun k => u.1.shown (ℓ, k)) y m) u.2.1).map fun w =>
        (some (u.1.lasting.getD y.p 0, w.1), u.1.noting [(ℓ, w.1)], w.2, r.2)
    | _, _ => PMF.pure (none, u.1, u.2.1, r.2)
  | x, u => (lateL h x (u.1, u.2.2)).map fun r => (r.1, r.2.1, u.2.1, r.2.2)
def newSpotL : (x : Move Y) → Book → Reply x → Option Spot | .inl x, b, r => newSpot x b.notes r | .inr _, _, _ => none
def earlyL (x : Move Y) (u : Book × Tab × σ) : PMF (Reply x × Book × Tab × σ) :=
  (readL h x u).bind fun w => (newSpotL x u.1 w.1).elim (PMF.pure w) fun z =>
    (read (lotLaw Y) z w.2.2.1).map fun v => (w.1, w.2.1, v.2, w.2.2.2)
theorem relay_other {x : Code.Move Y} (hx : ∀ p, x ≠ .corrupt p) (b : Book) : relay (.inl x) b =
    (fun r => (r.1, { b with notes := r.2 })) <$> (Code.relay x b.notes).via fun y => ask (.inl y) := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
theorem readL_other {x : Code.Move Y} (hx : ∀ p, x ≠ .corrupt p) (u) :
    readL h (.inl x) u = (lateL h (.inl x) (u.1, u.2.2)).map fun r => (r.1, r.2.1, u.2.1, r.2.2) := by
  cases x <;> first | rfl | exact absurd rfl (hx _)
theorem lawWith_via {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q') → σ → PMF (R' x × σ))
    (v : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) : lawWith h (p.via v) s = lawWith (fun x => lawWith h (v x)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, lawWith, ih]
  | ask x k ih => exact (Code.lawWith_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem lateL_other {x : Code.Move Y} (hx : ∀ p, x ≠ .corrupt p) (b : Book) (s : σ) : lateL h (.inl x) (b, s) =
    (lateStep (fun y => h (.inl y)) x (b.notes, s)).map fun r => (r.1, { b with notes := r.2.1 }, r.2.2) := by
  have e : (fun y => lawWith h (ask (.inl y))) = fun y => h (.inl y) := funext fun y => funext fun s => PMF.bind_pure _
  rw [lateL, relay_other hx, lawWith_map', lawWith_via, e, lateStep, PMF.map_comp, PMF.map_comp]; rfl
theorem earlyL_other {x : Code.Move Y} (hx : ∀ p, x ≠ .corrupt p) (b : Book) (T) (s : σ) : earlyL h (.inl x) (b, T, s) =
    (earlyStep (fun y => h (.inl y)) x (b.notes, T, s)).map fun r => (r.1, { b with notes := r.2.1 }, r.2.2) := by
  rw [earlyL, earlyStep, readL_other h hx, readStep_other _ hx, lateL_other h hx, PMF.map_comp, PMF.bind_map, PMF.bind_map,
    PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  simp only [comp, newSpotL]
  cases newSpot x b.notes w.1 with
  | none => rw [Option.elim_none, Option.elim_none, PMF.pure_map]
  | some z => rw [Option.elim_some, Option.elim_some, PMF.map_comp]; rfl

theorem step_idle (x : Move Y) (b s) (Φ : Reply x × Book × Tab × σ → ℝ≥0∞) (hΦ : ∀ r t s, Idle (lotLaw Y) fun T => Φ (r, t, T, s)) :
    (Idle (lotLaw Y) fun T => mean (readL h x (b, T, s)) Φ) ∧
      ∀ T, mean (earlyL h x (b, T, s)) Φ = mean (readL h x (b, T, s)) Φ := by
  refine ⟨?_, fun T => ?_⟩
  · rcases x with x | ℓ
    · by_cases c : ∃ p, x = .corrupt p
      · obtain ⟨p, rfl⟩ := c
        simp only [readL, mean_bind]
        refine idle_mean _ fun r => ?_
        cases r.1 with
        | none => simpa only [mean_pure] using hΦ _ _ _
        | some v => simp only [mean_map]; exact idle_run _ _ (fun a T => Φ (some ({ v.1 with lasting := b.lasting.getD p 0 },
            coinsOf p b.notes.coins, a), b.struck p ((b.notes.runsOf p).zip v.2) a, T, r.2)) fun a => hΦ _ _ _
      · simp only [readL_other h fun p e => c ⟨p, e⟩, mean_map]
        exact idle_mean _ fun r => hΦ _ _ _
    · simp only [readL, mean_bind]
      refine idle_mean _ fun r => ?_
      cases r.1 <;> cases b.notes.runs ℓ
      iterate 3 simpa only [mean_pure] using hΦ _ _ _
      next m y =>
        simp only [mean_map]
        exact idle_run _ _ (fun a T => Φ (some (b.lasting.getD y.p 0, a), b.noting [(ℓ, a)], T, r.2)) fun a => hΦ _ _ _
  · rw [earlyL, mean_bind]
    refine mean_congr _ fun w _ => ?_
    cases newSpotL x b w.1 with
    | none => exact mean_pure ..
    | some z => rw [Option.elim_some, mean_map]; exact (hΦ _ _ _ z _).symm

/-- The table holds only lots whose bytes were shown. -/
def Unread (b : Book) (T : Tab) : Prop := ∀ z, T z ≠ none → b.shown z ≠ none
theorem noted_of {b : Book} {l : List (ℕ × Draws)} {z : Spot} {d : Draws} (e : l.lookup z.1 = some d)
    (k : ∀ n ∈ z.2, d.2 n ≠ none) : (b.noting l).shown z ≠ none := by
  obtain ⟨ℓ, _ | n⟩ := z
  · simp only [Book.noting, e]; nofun
  · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (k n rfl)
    simp only [Book.noting, e, Option.bind_some, Option.elim_some, hw]; nofun
theorem noted_old {b : Book} {l z} (k : b.shown z ≠ none) : (b.noting l).shown z ≠ none := fun e =>
  k (Option.or_eq_none_iff.1 e).2
theorem lookup_pair {β γ : Type} {P : β → γ → Prop} : ∀ {l : List (ℕ × β)} {ds : List γ}, List.Forall₂ (fun x d => P x.2 d) l ds →
    l.Pairwise (fun x y => x.1 ≠ y.1) → ∀ x ∈ l, ∃ d, ((l.map (·.1)).zip ds).lookup x.1 = some d ∧ P x.2 d
  | _, _, .cons (a := y) (b := d) r t, pw, x, hx => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨d, by simp, r⟩
    · rw [beq_false_of_ne (List.rel_of_pairwise_cons pw hx).symm]; exact lookup_pair t pw.of_cons x hx
theorem mapM_support {γ α : Type} (p : γ → PMF α) : ∀ (l : List γ), ∀ r ∈ (l.mapM p).support,
    List.Forall₂ (fun x d => d ∈ (p x).support) l r
  | [], r, hr => by rw [List.mapM_nil] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .nil
  | x :: l, r, hr => by
    rw [List.mapM_cons] at hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact .cons ha (mapM_support p l b hb)
theorem mine_apart (t : Notes) (p : ℕ) (v : List (Nilas.Run Bytes Y.row.b)) :
    ((t.runsOf p).zip v).Pairwise fun x y => x.1.1 ≠ y.1.1 := by
  have pw₀ : (t.runsOf p).Pairwise fun x y => x.1 ≠ y.1 := List.Pairwise.filterMap _ (fun a a' (n : a ≠ a') b hb b' hb' => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact n) List.nodup_range
  exact (List.pairwise_map (f := Prod.fst) (R := fun x y : ℕ × Note => x.1 ≠ y.1)).1 (pw₀.sublist (zip_sub _ v))
theorem law_draw {Q σ α β γ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (P : PMF α) (k : α → β) (f : β × σ → γ) (s : σ) :
    (lawWith h (sample P >>= fun a => pure (k a)) s).map f = P.map fun a => f (k a, s) := PMF.map_comp (fun a => (k a, s)) P f
theorem late_corrupt (p : ℕ) (b : Book) (s : σ) : lateL h (.inl (.corrupt p)) (b, s) = (h (.inl (.corrupt p)) s).bind fun r =>
    match r.1 with
    | some v => (drawAll b ((b.notes.runsOf p).zip v.2)).map fun ds =>
        (some ({ v.1 with lasting := b.lasting.getD p 0 }, coinsOf p b.notes.coins, ds), b.struck p ((b.notes.runsOf p).zip v.2) ds, r.2)
    | none => PMF.pure (none, b, r.2) := by
  rw [lateL, relay, Code.lawWith_bind, show lawWith h (ask (.inl (.corrupt p))) s = h (.inl (.corrupt p)) s from PMF.bind_pure _,
    PMF.map_bind]
  refine congrArg _ (funext fun ⟨r, s'⟩ => ?_)
  cases r with
  | none => exact PMF.pure_map _ _
  | some v => exact law_draw h _ _ _ _
theorem late_leak (ℓ : ℕ) (b : Book) (s : σ) : lateL h (.inr ℓ) (b, s) = (h (.inr ℓ) s).bind fun r =>
    match r.1, b.notes.runs ℓ with
    | some m, some y => (draws (fun k => b.shown (ℓ, k)) y m).map fun d => (some (b.lasting.getD y.p 0, d), b.noting [(ℓ, d)], r.2)
    | _, _ => PMF.pure (none, b, r.2) := by
  rw [lateL, relay, Code.lawWith_bind, show lawWith h (ask (.inr ℓ)) s = h (.inr ℓ) s from PMF.bind_pure _, PMF.map_bind]
  refine congrArg _ (funext fun ⟨r, s'⟩ => ?_)
  cases r <;> cases b.notes.runs ℓ
  exacts [PMF.pure_map _ _, PMF.pure_map _ _, PMF.pure_map _ _, law_draw h _ _ _ _]
theorem step_once (ok : Y.Ok) (x : Move Y) (b T s) (j : Unread b T) :
    Coupled (fun u v => u.1 = v.1 ∧ (u.2.1, u.2.2.2) = v.2 ∧ Unread u.2.1 u.2.2.1) 1 0 (readL h x (b, T, s)) (lateL h x (b, s)) := by
  rcases x with x | ℓ
  swap
  · rw [late_leak, readL]
    refine coupled_each _ fun ⟨r, s'⟩ => ?_
    rcases r with _ | m <;> rcases b.notes.runs ℓ with _ | y
    iterate 3 exact Coupled.pure ⟨rfl, rfl, j⟩
    have one := once_reads ok ℓ (fun k => b.shown (ℓ, k)) y m T fun z hz => by_contra fun c => j z c (by rw [← hz.2.1, ← hz.1])
    refine Coupled.map ((coupled_supp one).mono (fun u d e => ?_) le_rfl le_rfl)
    obtain ⟨⟨rfl, e⟩, -, hs⟩ := e
    refine ⟨rfl, rfl, fun z hz => (e z hz).elim (fun c => noted_old (j z c)) fun c => ?_⟩
    exact noted_of (d := u.1) (by simp [c.1]) fun n hn => draws_has hs (c.2.2 n hn)
  by_cases c : ∃ p, x = .corrupt p
  swap
  · have hx := fun p e => c ⟨p, e⟩
    rw [readL_other h hx, lateL_other h hx, PMF.map_comp]
    exact Coupled.map ((Coupled.refl _).mono (fun u v e => e ▸ ⟨rfl, rfl, j⟩) le_rfl le_rfl)
  obtain ⟨p, rfl⟩ := c
  rw [late_corrupt, readL]
  refine coupled_each _ fun ⟨r, s'⟩ => ?_
  rcases r with _ | v
  · exact Coupled.pure ⟨rfl, rfl, j⟩
  have pw := mine_apart b.notes p v.2
  have one := Once.mapM (fun x : (ℕ × Note) × Nilas.Run Bytes Y.row.b => once_reads ok x.1.1 (fun k => b.shown (x.1.1, k)) x.1.2 x.2)
    _ (pw.imp fun n => Set.disjoint_left.2 fun z a c => n (a.1.symm.trans c.1)) T (by
      rintro z ⟨x, -, hz⟩
      exact by_contra fun c => j z c (by rw [← hz.2.1, ← hz.1]))
  refine Coupled.map ((coupled_supp one).mono (fun u ds e => ?_) le_rfl le_rfl)
  obtain ⟨⟨rfl, e⟩, -, hs⟩ := e
  refine ⟨rfl, rfl, fun z hz => (e z hz).elim (fun c => noted_old (j z c)) ?_⟩
  rintro ⟨x, hx, c⟩
  obtain ⟨d, e1, e2⟩ := lookup_pair (l := ((b.notes.runsOf p).zip v.2).map fun x => (x.1.1, x))
    (P := fun x d => d ∈ (draws (fun k => b.shown (x.1.1, k)) x.1.2 x.2).support)
    (List.forall₂_map_left_iff.2 (mapM_support _ _ _ hs)) (List.pairwise_map.2 pw) _ (List.mem_map_of_mem hx)
  rw [List.map_map] at e1
  exact noted_of (d := d) (c.1 ▸ e1) fun n hn => draws_has e2 (c.2.2 n hn)
end Refine.Nilas.Leaky
