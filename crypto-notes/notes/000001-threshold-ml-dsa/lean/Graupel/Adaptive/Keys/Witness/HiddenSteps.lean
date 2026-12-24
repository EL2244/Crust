import Graupel.Adaptive.Keys.Witness.HiddenWon
import Graupel.Adaptive.Keys.Witness.HiddenOpens
import Graupel.Adaptive.Keys.Witness.Limit
/-! # The form with hidden keys: the abort on collisions, the keys of pairs and the size of the bound -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden.Steps
open Classical Finset Function Common Common.Threshold Graupel.Control
open Graupel.Adaptive.After.Control (History first opening_eq moves passes Keyed sure_dealing law_dealing thief)
open Graupel.Adaptive.Control (start can_real fallen mem_fallen lifted oraOf prfOf)
open Graupel.Tamper (mm mb bm)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type}
attribute [local irreducible] Tamper.Short

set_option exponentiation.threshold 600 in
/-- The limit with hidden keys lies below that of Keys/Statement/Claim. -/
theorem limit_le (A : Adversary S F T N) (D table rel ε qH M) :
    Hidden.limit F T N A D table rel ε qH M ≤ After.limit F T N A D table rel ε qH M := by
  have c : 0 ≤ After.advCollision F T N A := ENNReal.toReal_nonneg
  have n : 0 ≤ calls qH M := by unfold calls; positivity
  have : calls qH M / 2 ^ 257 ≤ calls qH M / 2 ^ 256 := div_le_div_of_nonneg_left n (by positivity) (by norm_num)
  unfold Hidden.limit After.limit bound
  dsimp only
  linarith
/-- So the limit of the thief is small. -/
theorem thief_small (C C' : Finset Party) (c d msg rel ε qH M) (apart : Disjoint C C') (one : 1 ≤ T) (sum : #C + #C' = T) :
    Hidden.limit F T N (thief ideal F T N C C' c d msg) drawn Ideal.table rel ε qH M ≤ Sizes.size qH M ε 0 :=
  (limit_le ..).trans_eq ((Control.small E F T N C C' d msg rel ε qH M apart one sum).2 c)
/-- Oracle calls of the static family leave the state alone. -/
theorem sure_asks' {g : (z : Cell) → z.Ans} {test} (p : Prog Oracle Oracle.Ans α) {P} (h : Sure (fun z => g (.inr (.inl z))) p P) (a κ w l C u) :
    Sure g ((moves S F T N (Adaptive.Control.lifted F T N (asks F T N p))).serve (answer S F T N test) ⟨⟨a, true, κ, w, l⟩, C, u⟩)
      fun r => P r.1 ∧ r.2 = ⟨⟨a, true, κ, w, l⟩, C, u⟩ := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem sure_shared {g : (z : Cell) → z.Ans} {p : Prog Query Query.Ans α} {P} :
    Sure g (p.via shared) P ↔ Sure (fun z => g (.inr z)) p P := Adaptive.Control.sure_via (fun _ _ _ _ => Iff.rfl)
/-- One start step of an idle run. -/
theorem sure_start {g : (z : Cell) → z.Ans} {test} (κ : Keys) (w : Config (scheme F T N)) (l u) (j : Party) (run : ℕ) (t : Task)
    (ok : Falls.Steps F T N w.log j run (.inl (.other (.inl t)))) (idle : (w.state j : History E).1.run run = .idle)
    (id : (w.state j : History E).1.secrets.id = j) (hT : (w.state j : History E).1.secrets.T = T) (hN : (w.state j : History E).1.secrets.N = N)
    (many : T ≤ #t.signers) (m : j ∈ t.signers) (good : ∀ k ∈ t.signers, k.val < N) :
    Sure g (answer S F T N test (.inl (.inl (.step j run (.inl (.other (.inl t)))))) ⟨⟨true, true, κ, w, l⟩, ∅, u⟩) fun r => ∃ w' l' y n,
      r.2 = ⟨⟨true, true, κ, w', l'⟩, ∅, .task (w.state j : History E).1.secrets.handle t :: u⟩ ∧
      w'.log = w.log.add (.step j run (.inl (.other (.inl t))) y n) ∧ (w'.state j : History E).1.secrets = (w.state j : History E).1.secrets ∧
      ∀ r', r' ≠ run → (w'.state j : History E).1.run r' = (w.state j : History E).1.run r' := by
  rw [answer, reads_inside _ rfl, Falls.hosting]; erw [if_pos ok]
  show Sure g (_ <$> Prog.via _ (_ <$> _ <$> Prog.serve _ (Graupel.step (w.state j).1 run (.start t)) u)) _
  unfold Graupel.step
  simp only [idle]
  rw [if_pos ⟨id.symm ▸ m, hT.symm ▸ many, hN.symm ▸ good⟩]
  refine fun s _ => ⟨_, _, _, _, rfl, rfl, (congrArg (fun h : History E => h.1.secrets) (dif_pos rfl)).trans rfl, fun r' ne => ?_⟩
  exact (congrArg (fun h : History E => h.1.run r') (dif_pos rfl)).trans (update_of_ne ne ..)

/-- The keys, the polynomial, the keys of pairs and the draw of the source. -/
abbrev Drawn' (T : ℕ) := Keys × (Fin (T - 1) → RQ) × (Party × Party → Key) × (IdealKeygen.Bodies × Gamma × (Fin 3 → Parts))
variable (S F T N) in
/-- The forgery and the verdict. -/
def tail (pk : PK) (msg : Bytes) (s : Kept F T N) : Prog Cell Cell.Ans Prop :=
  (moves S F T N (Adaptive.Control.lifted F T N (breaker F T N pk msg))).serve (answer S F T N fun _ _ _ _ _ => True) s >>= fun r =>
      (fun forged => r.2.play.changed ∧ Short r.2.play.κ ∧ (∀ a ∈ r.2.hashed, ∀ b ∈ r.2.hashed, F.hash a = F.hash b → a = b) ∧ forged) <$>
        ((model F T N).forged 4 (Unsigned F T N .opened) r.1 r.2.play.g).via shared
theorem sure_tail {g : (z : Cell) → z.Ans} (κ : Keys) (w : Config (scheme F T N)) (l u msg) (one : 1 ≤ T) (opens : ∃ s, Graupel.Control.Opens κ.table.pk s)
    (pub : w.log.pub = κ.table) (len : w.log.events.length ≤ 2) (none : ∀ i, ¬ w.log.Corrupt i)
    (cmd : ∀ i run c, w.log.Started i run c → ∃ t, c = .other (.inl t)) :
    Sure g (tail S F T N κ.table.pk msg ⟨⟨true, true, κ, w, l⟩, ∅, u⟩) (· ↔ Short κ ∧ ∀ a ∈ u, ∀ b ∈ u, F.hash a = F.hash b → a = b) := by
  let g' : (z : Query) → z.Ans := fun z => g (.inr z)
  have fst : Sure (oraOf g') (digest (fun x => call (Oracle.H x)) κ.table.pk msg) (· = digestOf (oraOf g') κ.table.pk msg) := rfl
  refine sure_bind.2 ((sure_asks' (P := (· = forged T N (oraOf g') κ.table.pk msg)) _
    (fst.next ((sure_ask _).next ((sure_ask _).next (sure_pure.2 rfl)))) ..).mono ?_)
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  have win : Sure g' ((model F T N).forged 4 (Unsigned F T N .opened) (forged T N (oraOf g') κ.table.pk msg) w) id :=
    Adaptive.Control.sure_forged Adaptive.Control.unsigned_down
      (sure_wins (w := Adaptive.Control.down _ w) (pub := κ.table) (C := ∅) (n := 2)
      (cmd := fun _ _ c => ∃ t, c = .other (.inl t)) ⟨pub, by simpa [Adaptive.Control.down, Adaptive.Control.downLog] using len,
        fun i => ((congrFun (Adaptive.Control.alike (prf := prfOf g')).corrupt i).to_iff.symm).trans (iff_of_false (none i) (notMem_empty i)),
        fun i run c u => cmd i run c ((congrFun₃ (Adaptive.Control.alike (prf := prfOf g')).started i run c).mpr u)⟩
      (by rw [card_empty]; exact one) opens (fun _ _ _ _ _ ⟨_, e⟩ => nomatch e) fun _ _ _ ⟨_, e⟩ => nomatch e)
  refine sure_map.2 (sure_shared.2 (win.mono fun v hv => ?_))
  have v' : v := hv
  simp only [v', and_true, true_and]
variable (S F T N) in
/-- The two steps and the forgery. -/
def rest2 (d : Change) (j : Party) (t t' : Task) (msg : Bytes) (y : Drawn' T) : Prog Cell Cell.Ans Prop :=
  answer S F T N (fun _ _ _ _ _ => True) (.inl (.inl (.step j 0 (.inl (.other (.inl t))))))
    ⟨⟨true, true, d.moved (withParts y.1 y.2.2.2), changed F T N d (withParts y.1 y.2.2.2) (first F T N y.1 y.2.1 y.2.2.1), []⟩, ∅, []⟩ >>= fun r =>
  answer S F T N (fun _ _ _ _ _ => True) (.inl (.inl (.step j 1 (.inl (.other (.inl t')))))) r.2 >>= fun r' =>
  tail S F T N (d.moved (withParts y.1 y.2.2.2)).table.pk msg r'.2
theorem sure_rest2 {g : (z : Cell) → z.Ans} (d : Change) (h : Digest) (hd : d.handle = some h) (j : Party) (t t' : Task) (msg) (one : 1 ≤ T)
    (many : T ≤ #t.signers) (m : j ∈ t.signers) (good : ∀ k ∈ t.signers, k.val < N)
    (many' : T ≤ #t'.signers) (m' : j ∈ t'.signers) (good' : ∀ k ∈ t'.signers, k.val < N) (κ a K z) (key : Graupel.Adaptive.After.Control.Keyed κ) :
    Sure g (rest2 S F T N d j t t' msg (κ, a, K, z)) (· ↔ Short (d.moved (withParts κ z)) ∧ (t = t' ∨ F.hash (.task h t') ≠ F.hash (.task h t))) := by
  let w := changed F T N d (withParts κ z) (first F T N κ a K)
  have ok : Falls.Steps F T N w.log j 0 (.inl (.other (.inl t))) :=
    ⟨List.not_mem_nil, (Adaptive.Control.allows_down (prf := F.prf)).1 (allows_short (by simp [Adaptive.Control.downLog, w, changed, start]) ..),
      fun _ _ ⟨_, _, e⟩ => nomatch e⟩
  have hh : (w.state j : History E).1.secrets.handle = h := by
    show handle F T N d _ = h
    rw [handle, hd]; rfl
  have ev : w.log.events = [] := rfl
  have pub : w.log.pub = (d.moved (withParts κ z)).table := rfl
  have i0 : (w.state j : History E).1.secrets.id = j := rfl
  have t0 : (w.state j : History E).1.secrets.T = T := rfl
  have n0 : (w.state j : History E).1.secrets.N = N := rfl
  have r0 (r) : (w.state j : History E).1.run r = .idle := rfl
  have opens : ∃ s, Graupel.Control.Opens (d.moved (withParts κ z)).table.pk s := ⟨_, key.opens⟩
  unfold rest2
  show Sure g (answer S F T N _ _ ⟨⟨true, true, _, w, []⟩, ∅, []⟩ >>= _) _
  clear_value w
  generalize d.moved (withParts κ z) = κ' at *
  refine sure_bind.2 ((sure_start _ w [] [] j 0 t ok (r0 0) i0 t0 n0 many m good).mono ?_)
  rintro ⟨_, _⟩ ⟨w₁, l₁, y₁, n₁, rfl, log₁, sec₁, run₁⟩
  have ok₁ : Falls.Steps F T N w₁.log j 1 (.inl (.other (.inl t'))) := by
    rw [log₁]
    exact ⟨by simp [Log.Corrupt, Log.add, ev],
      (Adaptive.Control.allows_down (prf := F.prf)).1 (allows_short (by simp [Adaptive.Control.downLog, Log.add, ev]) ..),
      fun _ _ ⟨_, _, e⟩ => by simp [Log.add, ev] at e⟩
  refine sure_bind.2 ((sure_start _ w₁ l₁ _ j 1 t' ok₁ ((run₁ 1 (by decide)).trans (r0 1)) (by rw [sec₁, i0]) (by rw [sec₁, t0]) (by rw [sec₁, n0]) many' m' good').mono ?_)
  rintro ⟨_, _⟩ ⟨w₂, l₂, y₂, n₂, rfl, log₂, sec₂, -⟩
  rw [sec₁, hh]
  refine (sure_tail κ' w₂ l₂ _ msg one opens (by rw [log₂, log₁]; exact pub) (by simp [log₂, log₁, Log.add, ev])
    (fun i => by simp [log₂, log₁, Log.Corrupt, Log.add, ev]) fun i run c ⟨o, n, e⟩ => ?_).mono fun v hv => hv.trans ?_
  · simp only [log₂, log₁, Log.add, ev, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e <;> cases e <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and, and_true, implies_true]
    refine and_congr_right fun _ => ⟨fun u => (Classical.em (t = t')).imp_right fun ne e => ne (by cases u.1 e; rfl), fun u => ?_⟩
    rcases u with rfl | u
    exacts [⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun e => (u e).elim, fun e => (u e.symm).elim⟩]
variable (S F T N) in
/-- All draws up to the choice. -/
def prep (c : S.Choice) : Prog Query Query.Ans (Drawn' T) := dealing >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
  sample (unif (Party × Party → Key)) >>= fun K => (κ, a, K, ·) <$> sample (S.draw c κ)
theorem shape (c : S.Choice) (d : Change) (j : Party) (t t' : Task) (msg) :
    forge S F T N .opened (twice S F T N c d j t t' msg) =
      (Env.random (laws PrfInput.dist Query.law)).Pr ((prep S T c).via shared >>= rest2 S F T N d j t t' msg) := by
  unfold forge chance prep
  refine congrArg _ ?_
  rw [opening_eq]
  simp only [via_bind, via_sample, via_pure, Common.via_map, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, bm]
  refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => congrArg (Prog.draw _) (funext fun z => ?_)
  have empty : univ.filter (first F T N κ a K).log.Corrupt = ∅ := filter_false_of_mem fun _ _ => List.not_mem_nil
  show (answer S F T N (fun _ _ _ _ _ => True) (.inl (.inl (.step j 0 (.inl (.other (.inl t))))))
    ⟨⟨true, true, d.moved (withParts κ z), changed F T N d (withParts κ z) (first F T N κ a K), []⟩,
      univ.filter (first F T N κ a K).log.Corrupt, []⟩ >>= _) >>= _ = rest2 S F T N d j t t' msg (κ, a, K, z)
  rw [empty]
  unfold rest2 tail
  refine (LawfulMonad.bind_assoc (m := Prog Cell Cell.Ans) ..).trans (bind_congr fun r => ?_)
  exact (LawfulMonad.bind_assoc (m := Prog Cell Cell.Ans) ..).trans (bind_congr fun r' => rfl)
theorem two_steps (c : S.Choice) (d : Change) (h : Digest) (hd : d.handle = some h) (j : Party) (t t' : Task) (msg) (one : 1 ≤ T)
    (many : T ≤ #t.signers) (m : j ∈ t.signers) (good : ∀ k ∈ t.signers, k.val < N)
    (many' : T ≤ #t'.signers) (m' : j ∈ t'.signers) (good' : ∀ k ∈ t'.signers, k.val < N) :
    forge S F T N .opened (twice S F T N c d j t t' msg) =
      if t = t' ∨ F.hash (.task h t') ≠ F.hash (.task h t) then passes S c d else 0 := by
  have law0 : ((Env.random Query.law).law (prep S T c)).map (fun y => withParts y.1 y.2.2.2) =
      keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [prep, Out.law_random, lazy_bind, ← law_dealing, lazy_eq_map dealing, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  have law1 : (Env.random (laws PrfInput.dist Query.law)).law ((prep S T c).via shared) = (Env.random Query.law).law (prep S T c) := by
    rw [Out.law_random, Out.law_random]
    exact Hop.Moment.tables.1 _ _ _ _ _ Query.law (laws PrfInput.dist Query.law) Sum.inr (fun _ v => v) _ Sum.inr_injective fun _ => PMF.map_id _
  have sure (g : (z : Cell) → z.Ans) : Sure g ((prep S T c).via shared) fun y : Drawn' T => Sure g (rest2 S F T N d j t t' msg y)
      (· ↔ Short (d.moved (withParts y.1 y.2.2.2)) ∧ (t = t' ∨ F.hash (.task h t') ≠ F.hash (.task h t))) := by
    refine sure_shared.2 ?_
    unfold prep
    refine sure_dealing.bind fun κ key a _ K _ z _ => ?_
    exact sure_rest2 d h hd j t t' msg one many m good many' m' good' κ a K z key
  rw [shape, Tamper.Control.pr_first _ _ _ _ sure, law1, passes, ← law0, PMF.toOuterMeasure_map_apply]
  split_ifs with u <;> simp [u, Set.preimage]
end Graupel.Adaptive.After.Hidden.Steps
namespace Graupel.Adaptive.After.Hidden
theorem pairs : Pairs := fun _ _ _ _ _ _ _ _ _ _ _ _ _ lt hi hj =>
  ⟨if_pos ⟨⟨hi, hj⟩, nofun⟩, fun u => if_pos ⟨⟨hi, hj⟩, fun _ => ⟨lt.le, u, rfl⟩⟩, fun u => if_neg fun a => u (a.2 rfl).2.1⟩
theorem collides : Collides := fun _ _ _ _ _ c d h j t t' msg hd one ok =>
  have a := ok t (by simp); have b := ok t' (by simp)
  Steps.two_steps c d h hd j t t' msg one a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
theorem small : Small := fun _ _ _ _ C C' c d msg rel ε qH M => Steps.thief_small C C' c d msg rel ε qH M
end Graupel.Adaptive.After.Hidden
