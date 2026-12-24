import Flurry.Proof.SetupKem
import Flurry.Proof.SetupNamed
import Flurry.Proof.SetupCount
/-! # The strict game with uniform keys for honest pairs is the game with ideal set-up -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} {α σ : Type}

theorem run_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (M : Kernel R' σ) (k : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R α) (s : σ) : Flurry.run M (p.via k) s = Flurry.run (fun x s => Flurry.run M (k x) s) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x f ih => exact (run_bind' ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
variable (g : Ora G) (a : Rho × Mat)
abbrev idealK : Kernel (Call.Reply (G := G)) (Mem G × Secrets G) := atFixed g (real a.2) a.1 a.2
theorem ideal_askH (p : P α) (s) : Flurry.run (idealK g a) (p.via askH) s = (onH g p).map (·, s) := by
  induction p with
  | ret b => exact (PMF.pure_map (·, s) b).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    refine Eq.trans ?_ (ih (g.h y))
    show (atFixed g (real a.2) a.1 a.2 (.h y) s).bind _ = _
    rw [atFixed_f (c := real a.2) (F := fun _ y => g (.inl y)) (fun _ _ => rfl), PMF.pure_bind]; rfl
/-- The honest pairs hold the keys κ, and all other steps are hashed. -/
def given (κ : Bytes → Party G → Party G → PairKey) (e : (x : Ext G K) → P (x.Ans I)) : Steps G I K Unit
  | .encaps n i j k, _ => (onH g (e (.encaps n i j k))).map fun c => ((c.1, if (i, j) ∈ pairs G then κ n i j else g.key c.2 n i j), ())
  | x, t => still g e x t
variable (u : Party G → Party G → PairKey) (sk : Party G → I.SK) (dk : Party G → K.DK)
abbrev leftK := lowK g a (given (I := I) g (fun _ => u) (keyed sk dk))
def rightK : Kernel (Below G I K) (Mem G × Secrets G) := fun x s => Flurry.run (idealK g a) (down sk dk x) s
theorem right_ext (x : Ext G K) (s) : Flurry.run (rightK g a sk dk) (call (Sum.inr x)) s =
    (onH g (keyed (I := I) sk dk x)).map fun r => (x.at g r, s) := by
  have e (y : GIn G) : idealK g a (.g y) s = .pure (some (g (.inr y)), s) := rfl
  have k (r : x.Ans I) : Flurry.run (idealK g a) (x.hashed askKey r) s = .pure (x.at g r, s) := by
    cases x with
    | sign => rfl
    | _ => simp only [Ext.hashed, askKey, run_map, run_call, e, PMF.pure_map]; rfl
  rw [run_call, rightK, down, run_bind, ideal_askH, PMF.bind_map]
  exact congrArg _ (funext k)
/-- The desks differ in the keys of honest pairs alone, and the named rows of parties that joined are the ideal keys. -/
structure Rel (s : Desk G I K × (Mem G × Secrets G) × Unit) (t : Desk G I K × Mem G × Secrets G) : Prop where
  desk : t.1 = { s.1 with sent := t.1.sent }
  sent : ∀ i j, (s.1.sent i j).map (·.1) = (t.1.sent i j).map (·.1) ∧ ((i, j) ∉ pairs G → s.1.sent i j = t.1.sent i j) ∧
    (s.1.h ≠ none → (i, j) ∈ pairs G → (s.1.sent i j).elim 0 (·.2) = u i j)
  mem : t.2 = (withNamed t.2.1.named s.2.1.1, withPair (pairKey · u) s.2.1.2)
  pair : s.2.1.2.pair = Mem.named
  rows : ∀ i ∈ s.1.joined, ∀ j, pairKey t.2.1 u i j = s.2.1.1.named i j
  within : Within s.1.joined s.2.1.1
abbrev Twin {β β' : Type} (Pre) (p : Act (Desk G I K) (Below G I K) β) (p' : Act (Desk G I K) (Below G I K) β') (Post) :=
  Both (leftK g a u sk dk) (rightK g a sk dk) Pre p p' Post (Rel u)
abbrev Same {β : Type} (b b' : β) (s : Desk G I K × (Mem G × Secrets G) × Unit) (t : Desk G I K × Mem G × Secrets G) :=
  Rel u s t ∧ b = b'
variable {g a u sk dk}
theorem twin_below (x : Call G) : Twin g a u sk dk (fun s t => Rel u s t ∧ Allowed s.1.joined x)
    (below x) (below x) (Same u) := by
  unfold below
  refine Both.bind (Mid := Same u) (.up (γ := x.Reply × Mem G × Secrets G) ?_) fun b _ => .fact (by rintro rfl; exact .last b fun _ _ h => h)
  rintro s t ⟨h, hx⟩
  obtain ⟨e, l⟩ := step_named (rho := a.1) (A := a.2) (n := t.2.1.named) (π' := (pairKey · u)) h.pair h.within hx h.rows
  refine ⟨idealK g a x s.2.1, fun r => (r.1, r.2, ()), fun r => (r.1, withNamed t.2.1.named r.2.1, withPair (pairKey · u) r.2.2),
    run_call .., ?_, fun r hr => ?_⟩
  · rw [run_call, rightK, down, run_call, h.mem]; exact (congrArg (fixed g) e).trans (fx_map ..)
  · obtain ⟨l1, l2, l3⟩ := fx_leaves (g := g) l r hr
    exact ⟨⟨h.desk, h.sent, rfl, l1, fun i hi j => l3 ▸ h.rows i hi j, l2⟩, rfl⟩
/-- A program on H gives one value on both sides. -/
theorem twin_plain {p p' : Prog _ (Below G I K) α} (q : P α) (h : ∀ s, Flurry.run (leftK g a u sk dk) p s = (onH g q).map (·, s))
    (h' : p'.via (down sk dk) = q.via askH) : Twin g a u sk dk (Rel u) (up p) (up p') (Same u) :=
  .up fun s t r => ⟨onH g q, (·, s.2), (·, t.2), h _, by rw [← ideal_askH, ← h', run_via]; rfl, fun _ _ => ⟨r, rfl⟩⟩
theorem twin_ext {x : Ext G K} (e : given g (fun _ => u) (keyed sk dk) x = still g (keyed (I := I) sk dk) x) :
    Twin g a u sk dk (Rel u) (ext x) (ext x) (Same u) :=
  .up fun s t r => ⟨onH g (keyed sk dk x), fun y => (x.at g y, s.2), fun y => (x.at g y, t.2),
    by rw [run_call]; simp only [leftK, lowK, e, still, PMF.map_comp]; rfl, right_ext .., fun _ _ => ⟨r, rfl⟩⟩
theorem twin_signs (i m) : Twin g a u sk dk (Rel u) (signs i m) (signs i m) (Same u) :=
  Both.bind (Mid := fun _ _ => Rel u) (.modify fun s t h => ⟨by rw [h.desk], h.sent, h.mem, h.pair, h.rows, h.within⟩)
    fun _ _ => twin_ext rfl
theorem twin_passes (i m x) : Twin g a u sk dk (Rel u) (passes i m x) (passes i m x)
    (Same u) := by
  unfold passes
  refine .get fun s t h => .pre (Pre' := Rel u) ?_ fun _ _ h => h.1
  rw [h.desk]
  refine (twin_plain (I.verify (s.1.vk i) m x) (run_askH g a _ _) (by simp only [via_via, Common.via_call, down, via_self])).bind
    fun _ _ => .fact fun e => .test (by rw [e]) (fun _ _ h => h) fun _ =>
      .modify fun s t h => ⟨⟨by rw [h.desk], h.sent, h.mem, h.pair, h.rows, h.within⟩, rfl⟩
theorem twin_tests {n : ℕ} {c : Fin n → Prop} [DecidablePred c] (i : Fin n → Party G) (m : Fin n → Bytes) (x : Fin n → I.Sig) :
    Twin g a u sk dk (Rel u)
    (each n fun j => if c j then passes (i j) (m j) (x j) else pure ()) (each n fun j => if c j then passes (i j) (m j) (x j) else pure ())
    fun _ _ => Rel u :=
  (Both.each (E := fun _ _ _ => True) fun _ => .ite _ (fun _ => (twin_passes ..).post fun _ _ _ _ h => ⟨h.1, trivial⟩)
    fun _ => .pure fun _ _ h => ⟨h, trivial⟩).post fun _ _ _ _ h => h.1
variable (S : Strings G K) (ek : Party G → K.EK)
theorem twin_list (h vk' ek') : Twin g a u sk dk (Rel u)
    (host S True ek (fun j => u j j) (.list h vk' ek')) (host S True ek 0 (.list h vk' ek')) (Same u) := by
  let E (i j : Party G) (y y' : Option ((K.CT × PairKey) × Option I.Sig)) : Prop :=
    y.map (fun y => (y.1.1, y.2)) = y'.map (fun y => (y.1.1, y.2)) ∧ ((i, j) ∉ pairs G → y = y') ∧
      ((i, j) ∈ pairs G → (y.map (·.1)).elim 0 (·.2) = u i j)
  dsimp only [host]
  refine .get fun s t r => .pre (Pre' := Rel u) ?_ fun _ _ h => h.1
  rw [r.desk]
  refine .test .rfl (fun _ _ h => h) fun _ => Both.bind (Both.each (E := fun i v v' => ∀ j, E i j (v j) (v' j)) fun i => .each fun j => .ite _ (fun _ => ?_)
    fun n => .pure fun _ _ h => ⟨h, rfl, fun _ => rfl, fun p => (n ⟨(mem_filter.1 p).2.2.1, (mem_filter.1 p).2.1⟩).elim⟩)
    fun out out' => .fact fun e => Both.bind (Mid := fun _ _ => Rel u) (.modify fun s t r => ?_) fun _ _ =>
      .pure fun _ _ h => ⟨h, funext fun i => funext fun j => (e i j).1⟩
  · refine Both.bind (Mid := fun c c' s t => Rel u s t ∧ c = (c'.1, if (i, j) ∈ pairs G then u i j else c'.2))
      (.up fun s t r => ⟨onH g (K.encaps (if j ∈ G.C then ek' j else ek j)), fun c => (_, s.2),
        fun c => ((c.1, g.key c.2 h i j), t.2), ?_, right_ext .., fun _ _ => ⟨r, rfl⟩⟩) fun c c' => .fact fun e => ?_
    · rw [run_call]; simp only [leftK, lowK, given, keyed, PMF.map_comp]; rfl
    · subst e
      exact (twin_signs ..).bind fun _ _ => .fact fun e => .pure fun _ _ h => ⟨h, by rw [e]; rfl,
        fun n => by simp [e, n], fun p => by simp [p]⟩
  · refine ⟨by rw [r.desk], fun i j => ⟨?_, fun n => congrArg (Option.map (·.1)) ((e i j).2.1 n), fun _ => (e i j).2.2⟩, r.mem, r.pair, r.rows,
      r.within⟩
    have := congrArg (Option.map (·.1)) (e i j).1
    simpa only [Option.map_map, comp_def] using this
theorem twin_join (j c) : Twin g a u sk dk (Rel u)
    (host S True ek (fun j => u j j) (.join j c)) (host S True ek 0 (.join j c)) (Same u) := by
  dsimp only [host]
  refine .get fun s t r => .pre (Pre' := Rel u) ?_ fun _ _ h => h.1
  rw [r.desk]
  refine .need _ (fun _ _ h => h) fun h eh => .test .rfl (fun _ _ h => h) fun ⟨hj, _⟩ => (twin_tests ..).bind fun _ _ =>
    .test (by simp only [(r.sent _ _).1]) (fun _ _ h => h) fun _ => Both.bind
    (Both.each (E := fun i v v' => v = if i ∈ G.C then v' else u (min j i) (max j i)) fun i => ?_) fun row row' => .fact fun e => ?_
  · have ne : s.1.h ≠ none := by simp [eh]
    refine .ite _ (fun e => .pure fun _ _ h => ⟨h, by simp [e, hj]⟩) fun n1 => .ite _ (fun l => .pure fun _ _ h => ⟨h, ?_⟩)
      fun n2 => .ite _ (fun p => .pure fun _ _ h => ⟨h, ?_⟩) fun p => ?_
    · split_ifs with hi
      · rw [(r.sent j i).2.1 fun p => (mem_filter.1 p).2.2.2 hi]
      · rw [min_eq_left l.le, max_eq_right l.le]; exact (r.sent j i).2.2 ne (mem_filter.2 ⟨mem_univ _, l, hj, hi⟩)
    · have l : i < j := lt_of_le_of_ne (not_lt.1 n2) n1
      rw [if_neg p.2, min_eq_right l.le, max_eq_left l.le]; exact (r.sent i j).2.2 ne (mem_filter.2 ⟨mem_univ _, l, p.2, hj⟩)
    · exact (twin_ext rfl).post
        fun _ _ _ _ h => ⟨h.1, by rw [if_pos (by simpa using p)]; exact h.2⟩
  · let Mid (s : Desk G I K × (Mem G × Secrets G) × Unit) (t : Desk G I K × Mem G × Secrets G) : Prop :=
      Rel u ({ s.1 with joined := insert j s.1.joined }, s.2) ({ t.1 with joined := insert j t.1.joined }, t.2)
    refine Both.bind (Mid := fun _ _ => Mid) (Both.bind (Mid := fun b b' s t => Mid s t ∧ b = some () ∧ b' = some ())
      (.up fun s t r => ⟨.pure (), fun _ => (some (), (s.2.1.1.afterName j row, s.2.1.2), ()),
        fun _ => (some (), t.2.1.afterName j row', t.2.2), ?_, ?_, fun _ _ => ⟨?_, rfl, rfl⟩⟩)
      fun _ _ => .fact (by rintro ⟨rfl, rfl⟩; exact .pure (a := ()) (a' := ()) fun _ _ h => h)) fun _ _ => .modify fun _ _ h => ⟨h, rfl⟩
    · rw [run_call, PMF.pure_map]; exact PMF.pure_map ..
    · rw [run_call, rightK, down, run_call, PMF.pure_map]; rfl
    · refine ⟨by rw [r.desk], r.sent, by rw [r.mem]; rfl, r.pair, fun i hi k => ?_,
        fun o x h => mem_insert_of_mem (r.within.1 o x h), fun o x h => mem_insert_of_mem (r.within.2 o x h)⟩
      by_cases ij : i = j
      · subst ij; simp only [pairKey, Mem.afterName, update_self, e]
      · simpa only [pairKey, Mem.afterName, update_of_ne ij] using r.rows i ((mem_insert.1 hi).resolve_left ij) k
theorem twin_host (x : Move G I K) : Twin g a u sk dk (Rel u)
    (host S True ek (fun j => u j j) x) (host S True ek 0 x) (Same u) := by
  cases x with
  | core x =>
    dsimp only [host]
    refine .get fun s t r => ?_
    rw [r.desk]
    refine .test .rfl (fun _ _ h => h.1) fun ok => (twin_below x).pre fun _ _ h => ⟨h.1, ?_⟩
    rw [h.2]; cases x <;> first | exact ok.elim | exact ok.2 | trivial
  | list h vk' ek' => exact twin_list S ek h vk' ek'
  | join j c => exact twin_join S ek j c
  | vouch κ =>
    dsimp only [host, below]
    refine .get fun s t r => .pre (Pre' := Rel u) ?_ fun _ _ h => h.1
    rw [r.desk]
    refine .need _ (fun _ _ h => h) fun h _ => ((twin_below (.vouch κ)).pre fun _ _ h => ⟨h, trivial⟩).bind fun _ _ =>
      .fact fun _ => Both.bind (Mid := fun m m' s t => Rel u s t ∧ m'.vouched = m.vouched)
      (Both.bind (Mid := fun b b' s t => Rel u s t ∧ ∃ m m', b = some m ∧ b' = some m' ∧ m'.vouched = m.vouched)
        (.up fun s t r => ⟨.pure (), fun _ => (some s.2.1.1, s.2), fun _ => (some t.2.1, t.2), ?_, ?_,
          fun _ _ => ⟨r, _, _, rfl, rfl, by rw [r.mem]; rfl⟩⟩)
        fun _ _ => .fact (by rintro ⟨m, m', rfl, rfl, v⟩; exact .pure (a := m) (a' := m') fun _ _ h => ⟨h, v⟩))
      fun _ _ => .fact fun e => e ▸ .need _ (fun _ _ h => h) fun _ _ => twin_signs ..
    · rw [run_call, PMF.pure_map]; exact PMF.pure_map ..
    · rw [run_call, rightK, down, run_call, PMF.pure_map]; rfl
  | other i m =>
    dsimp only [host]
    refine .get fun s t r => ?_
    rw [r.desk]
    exact .test .rfl (fun _ _ h => h.1) fun _ => (twin_signs ..).pre fun _ _ h => h.1
theorem twin_certified (o : Output G I w) : Twin g a u sk dk (Rel u)
    (certified S o) (certified S o) fun _ _ => Rel u := by
  unfold certified
  refine .get fun s t r => .pre (Pre' := Rel u) ?_ fun _ _ h => h.1
  rw [r.desk]
  exact .need _ (fun _ _ h => h) fun _ _ => .test .rfl (fun _ _ h => h) fun _ => (twin_tests ..).bind fun _ _ =>
    .pure fun _ _ h => h
theorem front_le (vk) (𝒜 : Adversary G I K w) (F : Many G w → Prop) :
    worth (leftK g a u sk dk) (fun y s => ind (Beyond y.1 (F y.1) s.1.1)) (front S True ek (fun j => u j j) vk 𝒜 a) (first, ()) ≤
    worth (rightK g a sk dk) (fun y s => ind (Beyond y.1 (F y.1) s.1)) (front S True ek 0 vk 𝒜 a)
      (.empty, ⟨(pairKey · u), 0, 0, 0⟩) := by
  rw [worth_front, worth_front]
  have last {s : Desk G I K × _} {t} (r : Rel u s t) (f : Many G w) : ind (Beyond f (F f) s.2.1.1) ≤ ind (Beyond f (F f) t.2.1) := by
    rw [r.mem]; exact le_rfl
  refine worth_le_of_rel (Rel u) (fun o s t r => (twin_certified S o).1 s t r _ _ (fun _ _ _ _ r => last r _) fun _ _ r => last r _)
    (fun x s t F F' r hF => ?_) _ _ _ ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl, fun h => (h rfl).elim⟩, rfl, rfl,
      fun _ h => absurd h (notMem_empty _), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  simp only [served, mean_map]
  exact (twin_host S ek x).1 s t r _ _ (fun _ _ _ _ h => h.2 ▸ hF _ _ _ h.1) fun _ _ h => hF _ _ _ h
/-- At fixed oracles, the strict game with uniform keys for honest pairs is won at most as often as the game with ideal set-up. -/
theorem given_le (𝒜 : Adversary G I K w) : ∃ q : Prog (Bytes ⊕ GIn G) (Low G) Prop,
    Strong.odds (toIdeal S 𝒜) Beyond = Pr (aside GIn.law q) ∧ ∀ g : Ora G,
    (mean (onH g (each G.N fun _ => I.keygen)) fun id => mean (onH g (each G.N fun _ => K.keygen)) fun kem =>
      mean (unif (Party G → Party G → PairKey)) fun u => value S (fun i => (kem i).1) (fun j => u j j) g 𝒜 (fun i => (id i).1)
        (given g (fun _ => u) (keyed (fun i => (id i).2) fun i => (kem i).2))) ≤ mean (fixed g q) ind := by
  refine ⟨_, rfl, fun g => ?_⟩
  have fin (a : Rho × Mat) (f : Many G w) (x : Mem G × Secrets G) : (mean (fixed g
      (readingAll (real a.2) a.2 (fun f ok _ m _ => Beyond f ok m) a.1 f x.2)) fun r => ind (r.1 x.1 r.2)) =
      ind (Beyond f (allBy g.h a.1 a.2 f) x.1) := by
    obtain ⟨_, -, e⟩ := gives_readingAll (real_fips g a.2) a.2 (fun f ok _ m _ => Beyond f ok m) a.1 f x.2 trivial
    rw [e, mean_pure]; rfl
  have right (a : Rho × Mat) (s) : worth (idealK g a) (fun f x => ind (Beyond f (allBy g.h a.1 a.2 f) x.1)) (toIdeal S 𝒜 a.1 a.2) s =
      mean (onH g (each G.N fun _ => I.keygen)) fun id => mean (onH g (each G.N fun _ => K.keygen)) fun kem =>
        worth (rightK g a (fun i => (id i).2) fun i => (kem i).2) (fun y s => ind (Beyond y.1 (allBy g.h a.1 a.2 y.1) s.1))
          (front S True (fun i => (kem i).1) 0 (fun i => (id i).1) 𝒜 a) s := by
    simp only [toIdeal, worth, run_bind, ideal_askH, mean_bind, mean_map, run_pure, mean_pure]
    simp only [run_via]
    rfl
  simp only [fx_bind, fx_sample, mean_bind, mean_play, value, onH]
  refine le_trans (mean_mono _ fun id _ => mean_mono _ fun kem _ => mean_mono _ fun u _ => mean_mono _ fun a _ =>
    front_le S _ _ 𝒜 (allBy g.h a.1 a.2)) (le_of_eq ?_)
  trans mean (unif (Party G → Party G → PairKey)) fun u => mean (unif (Rho × Mat)) fun a =>
    worth (idealK g a) (fun f x => ind (Beyond f (allBy g.h a.1 a.2 f) x.1)) (toIdeal S 𝒜 a.1 a.2) (.empty, ⟨(pairKey · u), 0, 0, 0⟩)
  · simp only [right]
    refine Eq.trans (congrArg _ (funext fun _ => (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..)))) ?_
    exact (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..))
  · simp only [mean_unif_prod, ← fin]
    rw [mean_comm (unif Mat)]
    exact congrArg _ (funext fun _ => mean_comm ..)
end Flurry.Setup
