import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Headline
import Sylvanite.Proof.HeadlineKeccak
import Sylvanite.Proof.Impl.ReduceSharpSuites
import Sylvanite.Proof.Impl.ReduceSpongeSharp
import Sylvanite.Proof.Math.Cost.Rounding
import Sylvanite.Witness.ServerRefuted
/-!
The hypotheses of every field of `Sharp` can be met and `Runs` can fail. The advantages of the machines for `omu`
and for `poprf` and `omuAll` are large for a forger whose free computation finds the key; that they are small
for others is the assumption. The client of the specification meets the hypotheses too; that it succeeds is not
shown here, and its coins are not words.
-/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Witness.Timed
open Cost Final Model Scheme Suites Bridge _root_.Sylvanite.Comp
variable {L α : Type}

theorem refuses {X RX} (t) : ¬ Machine.Runs (X := X) (RX := RX) (.pure (none : Option α)) t := nofun
theorem too_slow {X RX} (t) (a : α) :
    ¬ Machine.Runs (X := X) (RX := RX) (.query (.inl (.tick (t + 1))) fun _ => .pure (some a)) t :=
  fun h => absurd h.1 (by simp)
/-- One unlucky word is enough. -/
theorem one_path {X RX} (t) (a : α) : ¬ Machine.Runs (X := X) (RX := RX)
    (.query (.inl .word) fun w => .pure (if w = 0 then none else some a)) t := fun h => by
  simpa [Comp.Bound] using h.2 0

/-- Ticks, hashes the cut key, sends it as a request and tests a cut answer. -/
def relay (a : α) : timed.Adv Srv (Srv.Ans L) α :=
  .query (.inr (.key none)) fun k => .query (.inl (.inl (5 : ℕ))) fun _ =>
    .query (.inl (.inr ((k.2.elim [] Prod.fst).take 100))) fun _ =>
    .query (.inr (.eval 0 [] ((k.2.elim [] Prod.fst).take 100))) fun r =>
    .query (.inr (.check 0 [] [] ((r.2.getD []).take num(digestBytes)))) fun _ => .pure a
/-- The same after a session and a direct evaluation. -/
def busy (a : α) : timed.Adv Srv (Srv.Ans L) α :=
  .query (.inr (.session 0 [] [[1]] true)) fun _ => .query (.inr (.value 0 [] [2])) fun _ => relay a

theorem step {Q R} {w : Q → ℕ} {q} {k : R q → Comp Q R α} {n} (e : w q ≤ n) (h : ∀ r, (k r).Cost w (n - w q)) :
    (Comp.query q k).Cost w n := Cost.query' h (by omega)

theorem pay {Q R} {w : Q → ℕ} {q} {k : R q → Comp Q R α} {n P} (c) (e : w q ≤ c) (h : ∀ r, (k r).Bound w (n - c) P)
    (l : c ≤ n := by omega) : (Comp.query q k).Bound w n P := ⟨by omega, fun r => (h r).mono (by omega) fun _ => id⟩

theorem relay_writes (a : α) (l) {P : α → Prop} (h : P a) :
    let w (m : List Final.Bytes) := if m.length ≤ 2 ^ 10 ∧ ∀ b ∈ m, b.length < 2 ^ 30 then size m + 1 else l + 1
    (relay (L := L) a).Bound (Sum.elim (Sum.elim (fun _ => 0) fun b => w [b]) fun q =>
      if ∀ i ∈ srvNums q, i < 2 ^ 128 then w (srvStrs q) else l + 1) num(digestBytes + 210) P := by
  intro w
  unfold relay
  refine pay 1 ?_ fun _ => ?_; rotate_left
  refine pay 0 (by exact le_rfl) fun _ => ?_
  refine pay 102 ?_ fun _ => ?_; rotate_left
  refine pay 103 ?_ fun _ => ?_; rotate_left
  refine pay num(digestBytes + 4) ?_ fun _ => ?_; rotate_left
  · exact h
  all_goals simp [w, srvNums, srvStrs, size]
  all_goals omega

theorem relay_omu : let A := relay (L := L) ((0, [], [([1], [2])]) : Forgery); let n : Count := ⟨1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
    AtServers A n ∧ Calls A corrupts 0 ∧ Wide A srvNums srvStrs forged (1 - ·.wCheck) n 5 300 ∧
      Words isTick A := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_, by decide⟩, ?_⟩
  any_goals (iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [Srv.wCheck]) fun _ => ?_); exact .pure ..
  · exact (relay_writes _ 300 (by simp [forged, size])).mono (by omega) fun _ => id
  · iterate 5 refine .query _ _ fun _ => ?_
    exact .pure _

/-- For `poprf` and `omuAll`. -/
theorem busy_hyps (a : α) : let A := busy (L := L) a; let n : Count := ⟨1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0⟩
    AtServers A n ∧ Calls A corrupts 0 ∧ Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n 5 400 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_, by decide⟩⟩
  any_goals (iterate 7 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [Srv.wCheck]) fun _ => ?_); exact .pure ..
  unfold busy
  refine pay 5 ?_ fun _ => ?_; rotate_left
  refine pay 4 ?_ fun _ => ?_; rotate_left
  · exact (relay_writes a 400 (by simp [size])).mono (by omega) fun _ => id
  all_goals simp [srvNums, srvStrs, size]

/-- The same adversary with its tests and bytes counted. -/
theorem busy_sharp (a : α) : let A := busy (L := L) a; let n : Count := ⟨1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0⟩
    Asks A srvStrs corrupts ⟨1, 101, 0⟩ 400 ∧ Wide A srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n 5 400 := by
  obtain ⟨-, c, e⟩ := busy_hyps (L := L) a
  refine ⟨⟨?_, ?_, c, ?_⟩, e⟩
  · iterate 4 refine step (by exact Nat.zero_le _) fun _ => ?_
    refine Cost.query' (n := 0) (fun _ => ?_) (by show (if _ then 1 else 0) + 0 ≤ 1; split <;> omega)
    iterate 2 refine step (by exact le_rfl) fun _ => ?_
    exact .pure ..
  · iterate 4 refine step (by exact Nat.zero_le _) fun _ => ?_
    refine Cost.query' (n := 0) (fun _ => ?_) (by show (if _ then List.length _ + 1 else 0) + 0 ≤ 101; split <;> simp)
    iterate 2 refine step (by exact le_rfl) fun _ => ?_
    exact .pure ..
  · refine (bound_dominate (β := 1) e.1.2 (Cost.smul 0 e.1.1) ?_).cost.mono (by omega)
    rintro (_ | q) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
    · omega
    · split_ifs at h ⊢ <;> omega

theorem relay_checks : let A := relay (L := L) ((0, [], [([1], [2])]) : Forgery)
    Checks A ⟨1, 100, 0⟩ 200 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [Srv.wCheck]) fun _ => ?_
    exact .pure ..
  · iterate 4 refine step (by first | exact Nat.zero_le _ | simp [Srv.wCheck]) fun _ => ?_
    refine step ?_ fun _ => .pure ..
    simp [Srv.wCheck, srvStrs, size]
  · iterate 5 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [corrupts]) fun _ => ?_
    exact .pure ..
  · unfold relay
    refine pay 1 ?_ fun _ => ?_; rotate_left
    refine pay 0 (by exact le_rfl) fun _ => ?_
    refine pay 0 (by exact le_rfl) fun _ => ?_
    refine pay 103 ?_ fun _ => ?_; rotate_left
    refine pay 0 ?_ fun _ => ?_; rotate_left
    all_goals simp [srvStrs, size, forged, Comp.Bound, Srv.wCheck]
    all_goals omega

/-- A password of one byte, from a uniform word. -/
def low (w : Word) : Final.Bytes := [w.setWidth 8]
noncomputable def thief : timed.Adv Pw (Pw.Ans L) Final.Bytes :=
  .query (.inr (.enrol ((PMF.uniformOfFintype Word).map low))) fun _ =>
    .query (.inr (.srv (.key none))) fun _ => .query (.inr (.steal 0 [])) fun _ => .pure [7]
noncomputable def drawer : timed.Adv Told (Told.Out L) Final.Bytes :=
  .query (.inl (.inl (1 : ℕ))) fun _ => .sample (PMF.uniformOfFintype Word) fun w => .query (.inr (.set (low w))) fun _ =>
    .query (.inr (.pw (.srv (.key none)))) fun _ => .query (.inr (.pw (.steal 0 []))) fun _ => .pure [7]

theorem password_hyps : let n : Count := ⟨0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0⟩
    Within (thief (L := L)) Pw.srvCalls Pw.cliCalls n ∧ Cost.Alike (drawer (L := L)) (drawn thief) ∧
      Within (drawer (L := L)) Told.srvCalls Told.cliCalls n ∧ Calls (drawer (L := L)) Told.spare 1 ∧
      Wide (drawer (L := L)) toldNums toldStrs (fun _ => []) (fun _ => 1) n 1 6 ∧ Words isTick (drawer (L := L)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ g t => ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_, by decide⟩, ?_⟩
  iterate 11
    iterate 3 refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => ?_
    exact .pure ..
  · show PMF.bind _ _ = PMF.bind (PMF.map low _) _
    rw [PMF.bind_map]; rfl
  any_goals
    refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => .sample _ _ _ fun _ => ?_
    iterate 3 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp) fun _ => ?_
    exact .pure ..
  · refine pay 0 (by exact le_rfl) fun _ => ?_
    simp [Comp.Bound, toldNums, toldStrs, srvNums, srvStrs, size, low]
  · refine .word _ _ le_rfl fun _ _ => ?_
    iterate 3 refine .query _ _ fun _ => ?_
    exact .pure _

theorem drawer_asks : Asks (drawer (L := L)) toldStrs Told.spare ⟨0, 0, 1⟩ 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => .sample _ _ _ fun _ => ?_
    iterate 3 refine step (by first | exact le_rfl | exact Nat.zero_le _ | simp [toldStrs, srvStrs, size, low, Told.spare, corrupts]) fun _ => ?_
    exact .pure ..

/-- Ten passwords of one byte; `tenth` enrols one of them. -/
def digit (i : ZMod 10) : Final.Bytes := [BitVec.ofNat 8 i.val]
noncomputable def tenth : timed.Adv Pw (Pw.Ans L) Final.Bytes :=
  .query (.inr (.enrol ((PMF.uniformOfFintype _).map digit))) fun _ => .pure [7]
noncomputable def tenthDrawer : timed.Adv Told (Told.Out L) Final.Bytes :=
  .query (.inl (.inl (1 : ℕ))) fun _ => .sample (PMF.uniformOfFintype Word) fun w =>
    .query (.inr (.set (digit w.toNat))) fun _ => .pure [7]

/-- A program with words as coins draws from the rounded law. -/
theorem rounded_hyps : ∃ r, Rounds r (10 / 2 ^ 64) ∧ Cost.Alike (tenthDrawer (L := L)) (drawn (rounded r tenth)) ∧
    Words isTick (tenthDrawer (L := L)) := by
  refine ⟨_, (by norm_num : ((10 : ℕ) : ℝ≥0∞) / 2 ^ (64 * 1) = 10 / 2 ^ 64) ▸ rounds_uniform 10 1 digit, fun _ g t => ?_,
    .word _ _ le_rfl fun _ _ => .query _ _ fun _ => .pure _⟩
  show PMF.bind _ _ = PMF.bind (@ite _ _ (Classical.propDecidable _) _ _) _
  rw [if_pos rfl, PMF.bind_map, Sample.words, PMF.bind_map, ← Sample.uniform_map_equiv (Equiv.funUnique (Fin 1) Word),
    PMF.bind_map]
  congr 1

/-- The bounds on calls and effort, for the rounded law. -/
theorem rounded_counts (r) : let n : Count := ⟨0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    Within (rounded r (tenth (L := L))) Pw.srvCalls Pw.cliCalls n ∧
      Within (tenthDrawer (L := L)) Told.srvCalls Told.cliCalls n ∧ Calls (tenthDrawer (L := L)) Told.spare 1 ∧
      Wide (tenthDrawer (L := L)) toldNums toldStrs (fun _ => []) (fun _ => 1) n 1 3 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨⟨?_, ?_⟩, ?_, by decide⟩⟩
  iterate 11 exact step (by exact Nat.zero_le _) fun _ => .pure ..
  any_goals
    refine step (by first | exact le_rfl | exact Nat.zero_le _) fun _ => .sample _ _ _ fun _ => ?_
    exact step (by first | exact le_rfl | exact Nat.zero_le _ | simp) fun _ => .pure ..
  refine pay 0 (by exact le_rfl) fun _ => ?_
  simp [Comp.Bound, toldNums, toldStrs, size, digit]

/-! ### The advantages are needed -/

theorem all_subst {Q Q' R R'} {P : α → Prop} {c : Comp Q R α} (h : Omu.All P c) (g : ∀ q, Comp Q' R' (R q)) :
    Omu.All P (c.subst g) := by
  induction c with
  | pure a => exact h
  | query q k ih => exact Omu.All.bind _ fun r => ih r (h r)
  | sample p k ih => exact fun b => ih b (h b)

theorem bound_of {Q R} {w : Q → ℕ} {P : α → Prop} {c : Comp Q R α} {n} (h : c.Cost w n) (a : Omu.All P c) :
    c.Bound w n P := by
  induction h with
  | pure => exact a
  | query q k n _ ih => exact ⟨by omega, fun r => Bound.mono (ih r (a r)) (by omega) fun _ => id⟩
  | sample p k n _ ih => exact fun b => ih b (a b)

theorem bytes_le {c : Comp Final.Bytes (RB Final.Bytes Block) α} {n} (h : c.QBound n) (s : c.Cost (wLong (2 ^ 22)) 0)
    {w : Final.Bytes → ℕ} {m} (e : ∀ b, b.length < 2 ^ 22 → w b ≤ m) : c.Cost w (m * n) := by
  induction c generalizing n with
  | pure a => exact .pure ..
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b) (s.of_sample b)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    obtain ⟨s1, s2⟩ := s.of_query
    have : w q ≤ m := e q (by simpa [wLong] using s1)
    refine Cost.query' (fun r => ih r (h2 r) (by simpa using s2 r)) ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
    simp [Nat.mul_add]; omega

variable {S : Scheme Final.Bytes (RB Final.Bytes Block) L} (S' : Scheme Final.Bytes (RB Final.Bytes Block) L)

/-- The honest client: validates the key, runs a session and tests its first output. -/
noncomputable def honest (S : Scheme Final.Bytes (RB Final.Bytes Block) L) (L') : timed.Adv Srv (Srv.Ans L') Bool :=
  .query (.inr (.key none)) fun k => alone (hon (S.validate (k.2.elim [] Prod.fst) (k.2.map Prod.snd))) >>= fun ck =>
    ck.2.elim (.pure false) fun ck => alone (hon (S.blind ck [] (List.replicate S.nOut [1]))) >>= fun b =>
    b.2.elim (.pure false) fun b => .query (.inr (.eval 0 [] (b.1.take (2 ^ 20)))) fun r =>
    alone (hon (S.finalize b.2 (r.2.getD []))) >>= fun y =>
    .query (.inr (.check 0 [] [1] (((y.1.2.getD []).headD []).take num(digestBytes)))) fun v => .pure v.2

theorem honest_hyps {L' X cK cE cV} (c : S.Costs X cK (2 ^ 30) (2 ^ 38) cE 32 cV) (s : ShortCalls S) :
    let n : Count := ⟨2 ^ 39, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
    AtServers (honest S L') n ∧ Calls (honest S L') corrupts 0 ∧
      Wide (honest S L') srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n 0 (2 ^ 63) := by
  have b : ∀ (u : ℕ → ℕ) (w : Final.Bytes → ℕ) (v : Srv → ℕ) m x y z n, (∀ b, b.length < 2 ^ 22 → w b ≤ m) →
      v (.key none) ≤ x → (∀ r : Final.Bytes, v (.eval 0 [] (r.take (2 ^ 20))) ≤ y) →
      (∀ r : Final.Bytes, v (.check 0 [] [1] (r.take num(digestBytes))) ≤ z) → x + y + z + m * 2 ^ 39 ≤ n →
      (honest S L').Bound (Sum.elim (Sum.elim u w) v) n fun _ => True := fun u w v m x y z n hw hx hy hz hn => by
    have a : ∀ {β} {p : Comp Final.Bytes (RB Final.Bytes Block) β} {k}, p.QBound k → p.Cost (wLong (2 ^ 22)) 0 →
        (alone (hon p) : timed.Adv Srv (Srv.Ans L') β).Bound (Sum.elim (Sum.elim u w) v) (m * k) fun _ => True :=
      fun q t => Bound.subst (w := Sum.elim u w) (fun q => by exact Comp.Cost.ask _)
        (Bound.subst (fun q => by exact Comp.Cost.ask _) (Bound.of_cost (bytes_le q t hw)))
    refine pay x hx fun _ => (a (c.validate ..) (s.validate ..)).bind (m := y + z + m * (2 ^ 38 + 32))
      (fun ⟨_, o⟩ _ => ?_) (by omega)
    rcases o with _ | ck; · trivial
    refine (a (c.blind ..) (s.blind ..)).bind (m := y + z + m * 32) (fun ⟨_, o⟩ _ => ?_) (by omega)
    rcases o with _ | q; · trivial
    exact pay y (hy _) fun _ => (a (c.finalize ..) (s.finalize ..)).bind (m := z)
      (fun _ _ => pay z (hz _) fun _ => trivial) (by omega)
  have k : ∀ (v : Srv → ℕ) n, (∀ r r', v (.key none) + v (.eval 0 [] r) + v (.check 0 [] [1] r') ≤ n ∧
      v (.eval 0 [] r) = v (.eval 0 [] []) ∧ v (.check 0 [] [1] r') = v (.check 0 [] [1] [])) → Calls (honest S L') v n :=
    fun v n h => Cost.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)
      (b (fun _ => 0) (fun _ => 0) v 0 _ _ _ n (fun _ _ => le_rfl) le_rfl (fun r => (h _ []).2.1.le)
        (fun r => (h [] _).2.2.le) (by simpa using (h [] []).1)).cost
  refine ⟨⟨(b _ (fun _ => 1) (fun _ => 0) 1 0 0 0 _ (fun _ _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      (by norm_num)).cost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨(b _ (fun _ => 0) (fun _ => 0) 0 0 0 0 _ (fun _ _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl) le_rfl).cost,
    (b _ _ _ (2 ^ 23) 1 (2 ^ 21) 70 _ (fun b hb => ?_) ?_ (fun r => ?_) (fun r => ?_) (by norm_num)).mono le_rfl
      (by simp [size])⟩, k _ _ (by simp [Srv.wCheck]), by decide⟩
  any_goals exact k _ _ fun _ _ => ⟨by first | exact le_rfl | exact Nat.zero_le _, rfl, rfl⟩
  all_goals simp [srvNums, srvStrs, size]
  all_goals first | omega | (split <;> omega)

/-- Computes the function of the public key, at no tick. -/
noncomputable def solver (S : Scheme Final.Bytes (RB Final.Bytes Block) L) : timed.Adv Srv (Srv.Ans L) Forgery :=
  Omu.solver S timed [] []

theorem untimed_solver : untimed (solver S') = Omu.solver S' Rom [] [] := by
  simp only [solver, Omu.solver, untimed, subst_bind]
  refine congrArg₂ _ rfl (funext fun ⟨_, o⟩ => ?_)
  rcases o with _ | ⟨pk, r⟩; · rfl
  simp only [subst_bind, alone, hon, subst_subst]; rfl

theorem solver_ticks : Ticks (solver S') 0 := by
  refine (Comp.Cost.ask _).bind' (m := 0) (fun ⟨_, o⟩ => ?_) le_rfl
  rcases o with _ | ⟨pk, r⟩; · exact .pure _ _
  refine Cost.bind' (c := alone (M := timed) (hon (S'.fn pk r [] []))) (n := 0) (m := 0) ?_ (fun _ => .pure _ _) le_rfl
  unfold alone hon
  refine Cost.subst (w := Sum.elim (fun n : ℕ => n) fun _ => 0) (fun q => ?_) ?_
  · exact Comp.Cost.ask _
  exact Cost.subst (w := fun _ => 0) (fun q => by exact Comp.Cost.ask _) (Cost.zero _)

theorem solver_wins : Rom.run (hon (Omu.defined { S with fn := S'.fn } [] [])) true =
    S.omuAdv (Omu.solver S' Rom [] []) := by
  classical
  rw [omuAdv, Scheme.real]
  congr 2
  simp only [Omu.defined, omu, Omu.solver, wrap_bind, wrap_call, noted, serve_bind, serve_call,
    servers, newSeed, hon_bind, map_bind, bind_map_left, bind_assoc, pure_def, hon_pure,
    pure_bind']
  congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
  · simp [OneMore]
  simp only [note, Option.map_some, wrap_bind, wrap_alone, serve_bind, serve_alone,
    hon_bind, bind_map_left, bind_assoc, wrap_pure, serve_pure,
    pure_bind']
  congr 1; funext o; rcases o with _ | y
  · simp [OneMore]
  · rw [if_pos (by simp [OneMore]), Omu.serve_every (sk := sk) (pk := pk) rfl]; simp; rfl

theorem solves_large {Z Y} {M : Machines Z L} {k : Numbers} {good r} (T : Sharp r (S.play good Rom) S Y M k)
    (hr : r.weight ≤ 70) (hK : k.K ≤ 35) (e : ∀ H pk r, (S'.fn pk r [] []).eval H = (S.fn pk r [] []).eval H)
    (q : ∀ pk r, (S'.fn pk r [] []).QBound (2 ^ 31)) (s : ∀ pk r, (S'.fn pk r [] []).Cost (wLong (2 ^ 22)) 0)
    (a : ∀ pk r, Omu.All (fun y => ∀ b ∈ y, b.length = num(digestBytes)) (S'.fn pk r [] []))
    (w : 1 - 1 / 2 ^ 70 ≤ S.omuAdv (Omu.solver S Rom [] [])) :
    1 - 1 / 2 ^ 69 ≤ k.K * M.solves (M.omu 0 (solver S')) ∧
      1 - 1 / 2 ^ 69 ≤ k.K * M.solves (M.prf 1 0 (solver S')) := by
  have c := fun (w : Srv → ℕ) => Omu.solver_calls (S := S') (M := timed) w [] []
  have b : ∀ (w : Final.Bytes → ℕ) (v : Srv → ℕ) m n, (∀ b, b.length < 2 ^ 22 → w b ≤ m) → v (.key none) + m * 2 ^ 31 ≤ n →
      (solver S').Bound (Sum.elim (Sum.elim (fun _ => 0) w) v) n
        fun f => (∀ b ∈ forged f, b.length < 2 ^ 30) ∧ size (forged f) ≤ 70 := fun w v m n hw hn => by
    refine ⟨le_trans (by simp) hn, fun ⟨_, o⟩ => ?_⟩
    rcases o with _ | ⟨pk, r⟩; · exact ⟨by simp [forged], by simp [forged, size]⟩
    refine Bound.bind (c := alone (hon (S'.fn pk r [] []))) (n := m * 2 ^ 31) (m := 0) (Bound.subst (fun q => Comp.Cost.ask _) (Bound.subst (fun q => Comp.Cost.ask _)
      (bound_of (bytes_le (q pk r) (s pk r) hw) (a pk r)))) (fun y hy => ?_) (by simp at hn ⊢; omega)
    rcases y with _ | y
    · simp [Comp.Bound, forged, size]
    · simp [Comp.Bound, forged, size, hy y rfl]
  have a1 : AtServers (solver S') ⟨2 ^ 31, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :=
    ⟨(b (fun _ => 1) (fun _ => 0) 1 _ (fun _ _ => le_rfl) (by norm_num)).cost,
      c _, c _, c _, c _, c _, c _, c _, c _, c _, c _⟩
  have a2 : Effort (solver S') srvNums srvStrs forged 0 (2 ^ 55) :=
    ⟨solver_ticks _, (b _ _ (2 ^ 23) _ (fun b hb => by simp [size]; split <;> omega) (by simp [srvNums, srvStrs, size])).mono
      le_rfl fun _ x => ⟨x.1, x.2.trans (by norm_num)⟩⟩
  have a3 {out} (x : Effort (solver S') srvNums srvStrs out 0 (2 ^ 55)) :
      Wide (solver S') srvNums srvStrs out (1 - ·.wCheck) ⟨2 ^ 31, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 (2 ^ 55) :=
    ⟨x, (c _).mono (by simp [Srv.wCheck]), by norm_num⟩
  have h := (T.omu _ ⟨2 ^ 31, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0⟩ (2 ^ 44) 0 _ 70 a1
    ⟨c _, (c _).mono (by simp [Srv.wCheck]), c _, by
      convert (b (fun _ => 0) (fun q => (1 - q.wCheck) * (size (srvStrs q) + 1)) 0 70 (fun _ _ => le_rfl)
        (by simp [srvStrs, size, Srv.wCheck])).mono le_rfl fun _ x => x.2 using 2
      funext q; cases q <;> rfl⟩
    (a3 a2) (by simp) (by simp) rfl rfl rfl (by simp [strings])).1
  have h' := (T.omuAll _ _ ⟨2 ^ 31, 2 ^ 54, 0⟩ (2 ^ 44) 0 _ 1 a1
    ⟨(b _ _ 1 _ (fun b _ => by split <;> omega) (by norm_num)).cost,
      (b _ _ (2 ^ 22) _ (fun b _ => by split <;> omega) (by norm_num)).cost, c _, (c _).mono (by simp [srvStrs, size])⟩
    (a3 ⟨a2.1, a2.2.mono le_rfl (by simp [size])⟩) (by simp) (by simp) (by simp [strings]; omega)).1
  rw [untimed_solver] at h h'
  have w' : 1 - 1 / 2 ^ 70 ≤ S.omuAdv (Omu.solver S' Rom [] []) := by
    refine w.trans (le_of_eq_of_le (Omu.solver_wins [] []).symm (le_of_le_of_eq ?_ (solver_wins S')))
    rw [← pr_true_eq, ← pr_true_eq]
    refine (Model.Pointwise.rom.pr_le (ε := 0) fun H _ τ x t => ?_).trans_eq (add_zero _)
    simp only [at_run_hon, Omu.defined, eval_bind]
    refine le_of_eq_of_le ?_ le_self_add
    congr 3; funext _; congr 1; funext ⟨_, o⟩
    rcases o with _ | ⟨sk, pk⟩; · rfl
    simp only [eval_bind, e]; rfl
  refine ⟨Counts.needed_of w' (h.trans ?_), Counts.needed_of w' (h'.trans ?_)⟩
  all_goals
    simp only [server, Numbers.client, Finset.sum_range_one, mul_add, add_assoc, Nat.cast_zero, ENNReal.zero_div, zero_add]
    gcongr
    grw [hK]
    rw [← toReal_le_toReal (by finiteness) (by finiteness)]
    repeat rw [toReal_add (by finiteness) (by finiteness)]
    simp only [toReal_mul, toReal_div, toReal_pow, toReal_ofNat, toReal_natCast, toReal_one]
    set_option exponentiation.threshold 500 in norm_num

theorem lazy_len {P C K} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K} {k}
    (D : Data C (proofs C.hashes c k)) (pk r) : Omu.All (fun y => ∀ b ∈ y, b.length = num(digestBytes)) (D.lazySpec.fn pk r [] []) := by
  refine all_subst (all_subst (Omu.All.bind _ fun o => ?_) _) _
  rcases o with _ | ck; · nofun
  simp only [keyFn]; split
  · refine all_subst (Omu.All.bind _ fun _ => ?_) _
    split
    · refine Omu.All.bind _ fun _ => ?_
      split
      · nofun
      · exact Omu.All.bind _ fun d => by rintro _ ⟨⟩; simp [encD]
    · nofun
  · nofun

/-- Against the machines of `machines id cx conf`, the advantages of `solver` for `omu` and for `prf`, each times `K`,
are at least 1 - 1 / 2 ^ 69. -/
def Needed {P C K} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K} {kc}
    (D : Data C (proofs C.hashes c kc)) (id : Aeneas.Std.U8) (conf : ℕ → ℕ → sylvanite_reduce.omu.Conf) (k : Numbers) : Prop :=
  ∃ cx, sylvanite_core.api.context id = .ok (some cx) ∧
    let M : Machines (C.suite (proofs C.hashes c kc)) ℕ := (machines id cx conf).seeing _root_.id
    1 - 1 / 2 ^ 69 ≤ k.K * M.solves (M.omu 0 (solver D.lazySpec)) ∧
      1 - 1 / 2 ^ 69 ≤ k.K * M.solves (M.prf 1 0 (solver D.lazySpec))

open sylvanite_core sylvanite_reduce Impl
protected theorem _root_.Sylvanite.SuiteId.needed (s : SuiteId) : Needed s.D s.rust.id (confOf s.gauss s.gaussBits) s.numbers :=
  (s.sharpRates (.inl rfl) id).imp fun _ h => ⟨h.1, solves_large _ h.2 (by cases s <;> decide)
    (Nat.cast_le (α := ℝ≥0∞) (n := 35).2 (by cases s <;> decide))
    (fun H _ _ => by exact (lazy_refines s.fits s.proofFits s.small s.lazyFits H _).fn ..)
    (fun _ _ => ((s.lazy_costs _).fn ..).mono (by decide)) (fun _ _ => ShortCalls.fn (lazy_shortCalls ..) ..) (lazy_len _)
    (by rw [Counts.mapLeak_self]; exact s.solver_won ⟨by simp, fun _ => rfl, rfl, by simp⟩)⟩

/-- The honest client of `S` meets the hypotheses of `poprf`, for any leakage. -/
def Plays {L} (S : Scheme Final.Bytes (RB Final.Bytes Block) L) : Prop :=
  let n : Count := ⟨2 ^ 39, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
  ∀ L', AtServers (honest S L') n ∧ Calls (honest S L') corrupts 0 ∧
    Wide (honest S L') srvNums srvStrs (fun _ => []) (1 - ·.wCheck) n 0 (2 ^ 63)

/-- The client of the specification with lazy reading meets them. -/
theorem honest_plays (s : SuiteId) : Plays s.D.lazySpec :=
  fun _ => honest_hyps (s.lazy_costs _) (lazy_shortCalls ..)

end Sylvanite.Witness.Timed
