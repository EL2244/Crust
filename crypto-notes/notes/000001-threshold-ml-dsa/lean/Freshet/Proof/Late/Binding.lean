import Freshet.Proof.Late.Plan
import Freshet.Proof.Tools.RC
import Freshet.Proof.Tools.UntilBad
import ShortLived.Proof.SetsBase
import Common.Tools.Encoding
/-! # Tools for a binding under a fresh salt

Three tools. Two hosts that are coupled call by call, with errors that a potential pays, give close chances of a win. A run
that reads set points before `H` is a run on the table that lays the set points over the table of `H`. A fresh salt makes the
digest new, so the point of the challenge is new and no other input has that digest, except with a small chance. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Function
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

/-! ## A run with a potential -/
theorem oddsAt_le_one (p : P Prop) (T : Tb) : oddsAt p T ≤ 1 := mean_ind_le_one _ _
theorem oddsAt_ask (h : (x : Q) → σ → P (R x × σ)) (fin : α × σ → P Prop) (x : Q) (k : R x → Prog Q R α) (s : σ) (T : Tb) :
    oddsAt ((Prog.ask x k).serve h s >>= fin) T =
      mean (lawWith roH (h x s) T) fun r => oddsAt ((k r.1.1).serve h r.1.2 >>= fin) r.2 := by
  rw [show (Prog.ask x k).serve h s = h x s >>= fun r => (k r.1).serve h r.2 from rfl, LawfulMonad.bind_assoc, oddsAt_seq]
theorem oddsAt_draw (h : (x : Q) → σ → P (R x × σ)) (fin : α × σ → P Prop) (l : PMF β) (k : β → Prog Q R α) (s : σ) (T : Tb) :
    oddsAt ((Prog.draw l k).serve h s >>= fin) T = mean l fun b => oddsAt ((k b).serve h s >>= fin) T :=
  oddsAt_sample l (fun b => (k b).serve h s >>= fin) T
/-- From a state that is lost, and stays lost, the run wins with chance 0. -/
theorem oddsAt_lost {h : (x : Q) → σ → P (R x × σ)} {fin : α × σ → P Prop} {Lost : σ → Prop}
    (stays : ∀ x s, Lost s → Leaves (fun r => Lost r.2) (h x s)) (lost : ∀ a s T, Lost s → oddsAt (fin (a, s)) T = 0)
    (p : Prog Q R α) {s : σ} (hs : Lost s) (T : Tb) : oddsAt (p.serve h s >>= fin) T = 0 := by
  induction p generalizing s T with
  | ret a => exact lost a s T hs
  | draw l k ih => rw [oddsAt_draw]; exact le_antisymm (mean_le _ fun b _ => (ih b hs T).le) zero_le
  | ask x k ih =>
    rw [oddsAt_ask]
    exact le_antisymm (mean_le _ fun r hr => (ih _ (lawWith_leaves (stays x s hs) _ r hr) _).le) zero_le
/-- **A run with a potential.** Each call is coupled with an error that the potential `Φ` pays, up to states from which the left
side has lost. The number `n` counts the marked calls that are left. -/
theorem oddsAt_potential {h : (x : Q) → σ → P (R x × σ)} {h' : (x : Q) → τ → P (R x × τ)} {fin : α × σ → P Prop}
    {fin' : α × τ → P Prop} {o : Q → Bool} (Inv : ℕ → σ → Tb → τ → Tb → Prop) (Φ : ℕ → σ → ℝ≥0∞) (Lost : σ → Prop)
    (stays : ∀ x s, Lost s → Leaves (fun r => Lost r.2) (h x s)) (lost : ∀ a s T, Lost s → oddsAt (fin (a, s)) T = 0)
    (step : ∀ x n s T t T', (o x).toNat ≤ n → Inv n s T t T' → ¬ Lost s → ∃ ε Φ', ε + Φ' ≤ Φ n s ∧
      RCe (fun r r' => Lost r.1.2 ∨ (r.1.1 = r'.1.1 ∧ Inv (n - (o x).toNat) r.1.2 r.2 r'.1.2 r'.2 ∧
        Φ (n - (o x).toNat) r.1.2 ≤ Φ')) ε (h x s) (h' x t) T T')
    (last : ∀ a n s T t T', Inv n s T t T' → ¬ Lost s → oddsAt (fin (a, s)) T ≤ oddsAt (fin' (a, t)) T' + Φ n s)
    (p : Prog Q R α) {n : ℕ} (hp : p.Calls o n) {s : σ} {T : Tb} {t : τ} {T' : Tb} (hi : Inv n s T t T') :
    oddsAt (p.serve h s >>= fin) T ≤ oddsAt (p.serve h' t >>= fin') T' + Φ n s := by
  induction p generalizing n s T t T' with
  | ret a =>
    by_cases hl : Lost s
    · exact (lost a s T hl).le.trans zero_le
    · exact last a n s T t T' hi hl
  | draw l k ih =>
    rw [oddsAt_draw, oddsAt_draw, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hp b) hi
  | ask x k ih =>
    by_cases hl : Lost s
    · exact (oddsAt_lost stays lost _ hl T).le.trans zero_le
    obtain ⟨ε, Φ', hε, c⟩ := step x n s T t T' hp.1 hi hl
    rw [oddsAt_ask, oddsAt_ask]
    have := c (fun r => oddsAt ((k r.1.1).serve h r.1.2 >>= fin) r.2 - Φ')
      (fun r => oddsAt ((k r.1.1).serve h' r.1.2 >>= fin') r.2) (fun r => tsub_le_self.trans (oddsAt_le_one _ _))
      fun r r' e => by
        rcases e with e | ⟨e1, e2, e3⟩
        · rw [oddsAt_lost stays lost _ e]; simp
        · rw [← e1]; exact tsub_le_iff_right.2 ((ih r.1.1 (hp.2 _) e2).trans (add_le_add le_rfl e3))
    rw [one_mul] at this
    calc _ ≤ mean (lawWith roH (h x s) T) fun r => (oddsAt ((k r.1.1).serve h r.1.2 >>= fin) r.2 - Φ') + Φ' :=
          mean_mono _ fun r _ => le_tsub_add
      _ ≤ _ := by rw [mean_add_const]; exact (add_le_add this le_rfl).trans (by rw [add_assoc]; exact add_le_add le_rfl hε)
/-- A coupling of two tests in which a left win gives a right win bounds the chances. -/
theorem oddsAt_of_rce {p p' : P Prop} {T T' : Tb} {ε : ℝ≥0∞} (c : RCe (fun r r' => r.1 → r'.1) ε p p' T T') :
    oddsAt p T ≤ oddsAt p' T' + ε := by
  have := c (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ e => ind_mono e
  rwa [one_mul] at this

/-! ## Set points laid over the table of the hash -/
/-- The set points `tb` laid over the table `T`. -/
def atop (tb : Bytes → Option Out) (T : Tb) : Tb := fun x => (tb x).elim (T x) some
theorem over_empty (T : Tb) : atop (fun _ => none) T = T := rfl
theorem over_some {tb : Bytes → Option Out} {x : Bytes} {v : Out} (h : tb x = some v) (T : Tb) : atop tb T x = some v := by
  rw [atop, h]; rfl
theorem over_none {tb : Bytes → Option Out} {x : Bytes} (h : tb x = none) (T : Tb) : atop tb T x = T x := by
  rw [atop, h]; rfl
theorem over_eq_none {tb : Bytes → Option Out} {T : Tb} {x : Bytes} : atop tb T x = none ↔ tb x = none ∧ T x = none := by
  rcases h : tb x with _ | v
  · rw [over_none h]; simp
  · rw [over_some h]; simp
/-- To set a point is to write it into the laid table. -/
theorem over_set (tb : Bytes → Option Out) (T : Tb) (x : Bytes) (v : Out) :
    atop (update tb x (some v)) T = update (atop tb T) x (some v) := by
  funext y; by_cases e : y = x
  · subst e; rw [update_self, atop, update_self]; rfl
  · rw [update_of_ne e, atop, update_of_ne e]; rfl
/-- An answer of the hash at a point that is not set is written into the laid table too. -/
theorem over_read {tb : Bytes → Option Out} {x : Bytes} (h : tb x = none) (T : Tb) (v : Out) :
    atop tb (update T x (some v)) = update (atop tb T) x (some v) := by
  funext y; by_cases e : y = x
  · subst e; rw [update_self, over_none h, update_self]
  · rw [update_of_ne e, atop, atop, update_of_ne e]
theorem look_empty : look (fun _ => none) = call := rfl
theorem via_look_empty (p : P α) : p.via (R := fun _ => Out) (look fun _ => none) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem via_look_call (tb : Bytes → Option Out) (x : Bytes) : (call x : P Out).via (R := fun _ => Out) (look tb) = look tb x :=
  Sets.via_call _ _
/-- **A run that reads the set points first is a run on the laid table.** -/
theorem law_over (tb : Bytes → Option Out) (p : P α) (T : Tb) :
    (lawWith roH (p.via (R := fun _ => Out) (look tb)) T).map (fun r => (r.1, atop tb r.2)) = lawWith roH p (atop tb T) := by
  induction p generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => exact (PMF.map_bind _ _ _).trans (congrArg l.bind (funext fun b => ih b T))
  | ask x k ih =>
    show (lawWith roH (look tb x >>= fun r => (k r).via (R := fun _ => Out) (look tb)) T).map _ =
      (roH x (atop tb T)).bind fun r => lawWith roH (k r.1) r.2
    rw [lawWith_seq, PMF.map_bind]
    simp only [ih]
    rcases h : tb x with _ | v
    · rw [look, h, Option.elim_none, lawWith_call]
      rcases h' : T x with _ | v
      · rw [roH_none h', roH_none ((over_none h T).trans h'), PMF.bind_map, PMF.bind_map]
        exact congrArg _ (funext fun v => by simp only [comp, over_read h])
      · rw [roH_some h', roH_some ((over_none h T).trans h'), PMF.pure_bind, PMF.pure_bind]
    · rw [look, h, Option.elim_some, lawWith_pure, roH_some (over_some h T), PMF.pure_bind, PMF.pure_bind]
/-- One program under two tables of set points with one laid table: equal results and equal laid tables, on a result that the
run on the laid table can give and that meets `E`, which fails there with chance at most `ε`. -/
theorem rce_over {tb tb' : Bytes → Option Out} {T T' : Tb} (h : atop tb T = atop tb' T') (p : P α) {E : α × Tb → Prop}
    {ε : ℝ≥0∞} (hE : mean (lawWith roH p (atop tb T)) (fun r => ind (¬ E r)) ≤ ε) :
    RCe (fun r r' => r.1 = r'.1 ∧ atop tb r.2 = atop tb' r'.2 ∧
        (r.1, atop tb r.2) ∈ (lawWith roH p (atop tb T)).support ∧ E (r.1, atop tb r.2)) ε
      (p.via (R := fun _ => Out) (look tb)) (p.via (R := fun _ => Out) (look tb')) T T' := by
  have c := Coupled.and_left_err (Coupled.and_left (Coupled.refl (lawWith roH p (atop tb T))) fun _ ha => ha) hE
  have c' : Coupled (fun a b => (a = b ∧ a ∈ (lawWith roH p (atop tb T)).support) ∧ E a) 1 ε
      ((lawWith roH (p.via (R := fun _ => Out) (look tb)) T).map fun r => (r.1, atop tb r.2))
      ((lawWith roH (p.via (R := fun _ => Out) (look tb')) T').map fun r => (r.1, atop tb' r.2)) := by
    rw [law_over, law_over, ← h]; exact c
  exact c'.of_map.mono (fun r r' e => ⟨(Prod.ext_iff.1 e.1.1).1, (Prod.ext_iff.1 e.1.1).2, e.1.2, e.2⟩) le_rfl le_rfl
/-- The same with no error. -/
theorem rc_over {tb tb' : Bytes → Option Out} {T T' : Tb} (h : atop tb T = atop tb' T') (p : P α) :
    RCe (fun r r' => r.1 = r'.1 ∧ atop tb r.2 = atop tb' r'.2 ∧ (r.1, atop tb r.2) ∈ (lawWith roH p (atop tb T)).support) 0
      (p.via (R := fun _ => Out) (look tb)) (p.via (R := fun _ => Out) (look tb')) T T' :=
  rce_mono (rce_over h p (E := fun _ => True) (by simp [ind_neg])) (fun _ _ e => ⟨e.1, e.2.1, e.2.2.1⟩) le_rfl
/-- A run with at most `m` calls adds at most `m` points to the table. -/
theorem size_run {p : P α} {m : ℕ} (hp : Law.Calls (fun _ => true) p m) {U : Tb} {r : α × Tb}
    (hr : r ∈ (lawWith roH p U).support) : Tab.size r.2 ≤ Tab.size U + m := ro_table_grows _ hp (fun _ => rfl) U r hr
/-- A run keeps the answers that the table holds. -/
theorem keeps_run {p : P α} {U : Tb} {r : α × Tb} (hr : r ∈ (lawWith roH p U).support) {z : Bytes} {v : Out}
    (h : U z = some v) : r.2 z = some v := ro_keeps _ p h r hr

/-! ## The salt and the digest of a binding -/
/-- A uniform answer's first 64 bytes, followed by a fixed string, lie in a set of at most `k` strings with chance at most
`k / 2^512`. -/
theorem mean_take_place (post : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (unif Out) (fun o => ind (take 64 o ++ post ∈ D)) ≤ k / 2 ^ 512 := by
  have inj : Injective fun s : Bytes => s ++ post := fun s s' h => List.append_cancel_right h
  have hS : ((fun s : Bytes => s ++ post) ⁻¹' D).encard ≤ k := by
    rw [← inj.encard_image]
    exact (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans hD
  simpa using mean_take_set 64 (by norm_num) _ k hS
theorem formatted_inj {s s' : Salt} {m m' : Bytes} (h : formatted s m = formatted s' m') : s = s' ∧ m = m' := by
  simp only [formatted, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj (List.append_cancel_left h) (by simp)
  exact ⟨List.ofFn_injective h1, h2⟩
/-- A fresh salt puts the input of the digest in a set of at most `k` strings with chance at most `k / 2^384`. -/
theorem mean_salt_place (pre msg : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (unif Salt) (fun s => ind (pre ++ formatted s msg ∈ D)) ≤ k / 2 ^ 384 := by
  have inj : Injective fun s : Salt => pre ++ formatted s msg := fun s s' h => (formatted_inj (List.append_cancel_left h)).1
  have hS : ((fun s : Salt => pre ++ formatted s msg) ⁻¹' D).encard ≤ k := by
    rw [← inj.encard_image]
    exact (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans hD
  have := mean_unif_set _ k hS
  rw [show (Fintype.card Salt : ℝ≥0∞) = 2 ^ 384 from card_Seed] at this
  simpa using this
/-- The first part of a binding: the salt and the digest of the salted message. -/
def salted (h : Bytes → P Out) (pk : PK) (msg : Bytes) : P (Salt × Bytes) := do
  let salt ← sample (unif Salt)
  let mu ← digest h pk (formatted salt msg)
  pure (salt, mu)
theorem via_salted (h : Bytes → P Out) (pk : PK) (msg : Bytes) :
    (salted call pk msg).via (R := fun _ => Out) h = salted h pk msg := by
  simp only [salted, Sets.via_bind, Sets.via_digest, Sets.via_pure]; rfl
/-- A binding begins with `salted`. -/
theorem salted_seq (h : Bytes → P Out) (pk : PK) (msg : Bytes) (f : Salt → Bytes → P α) :
    (sample (unif Salt) >>= fun salt => digest h pk (formatted salt msg) >>= f salt) =
      salted h pk msg >>= fun x => f x.1 x.2 := by
  simp only [salted, LawfulMonad.bind_assoc, pure_bind]
theorem calls_salted (pk : PK) (msg : Bytes) : Law.Calls (fun _ => true) (salted call pk msg) 2 :=
  fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
theorem leaves_salted (h : Bytes → P Out) (pk : PK) (msg : Bytes) : Leaves (·.2.length = 64) (salted h pk msg) := by
  simp only [salted, digest, LawfulMonad.bind_assoc, pure_bind]
  exact leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => length_take64 _
/-- In the table `U`, the input of the digest of `m` under the key gives `mu`, and no other input does. -/
def Alone (U : Tb) (pk : PK) (m mu : Bytes) : Prop := ∃ h0 v, U pk.encode = some h0 ∧ U (take 64 h0 ++ m) = some v ∧
  take 64 v = mu ∧ ∀ y v', U y = some v' → take 64 v' = mu → y = take 64 h0 ++ m
/-- After the salt and the digest, from the table `U`: the point of the challenge is new, no value of `U` begins with the digest,
and only its own input gives the digest. -/
def New (U : Tb) (pk : PK) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (r : (Salt × Bytes) × Tb) : Prop :=
  r.2 (r.1.2 ++ w1Encode w1) = none ∧ (∀ y v, U y = some v → take 64 v ≠ r.1.2) ∧ Alone r.2 pk (formatted r.1.1 msg) r.1.2
/-- The first 64 bytes of the values of a table. -/
def heads (U : Tb) : Set Bytes := {m | ∃ y v, U y = some v ∧ take 64 v = m}
theorem heads_le (U : Tb) : (heads U).encard ≤ Tab.size U := by
  refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (fun y => (U y).elim [] (take 64)) (Tab.dom U))
  rintro m ⟨y, v, e, rfl⟩
  exact ⟨y, by simp [Tab.dom, e], by simp [e]⟩
/-- **The binding lemma.** -/
theorem binding_rare (pk : PK) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) {U : Tb} {N : ℕ} (hU : Tab.size U + 2 ≤ N) :
    mean (lawWith roH (salted call pk msg) U) (fun r => ind (¬ New U pk msg w1 r)) ≤ N / 2 ^ 384 + 2 * (N / 2 ^ 512) := by
  simp only [salted, digest, LawfulMonad.bind_assoc, pure_bind, mean_lawWith_sample_seq, mean_lawWith_call_seq,
    lawWith_pure, mean_pure]
  rw [mean_comm]
  refine mean_le _ fun r hr => ?_
  have s1 : Tab.size r.2 + 1 ≤ N := le_trans (add_le_add (ro_size _ hr) le_rfl) (by rw [add_assoc]; exact hU)
  have s0 : Tab.size r.2 ≤ N := le_self_add.trans s1
  have k0 : r.2 pk.encode = some r.1 := ro_holds _ hr
  have kU : ∀ y v, U y = some v → r.2 y = some v := fun y v e =>
    keeps_run (p := call pk.encode) (by rwa [lawWith_call]) e
  refine le_trans (mean_mono _ fun salt _ => ?_)
    ((mean_add_const _ (fun s => ind (take 64 r.1 ++ formatted s msg ∈ Tab.dom r.2)) _).trans_le
      (add_le_add (mean_salt_place _ _ _ N s0) le_rfl))
  set x := take 64 r.1 ++ formatted salt msg with hx
  by_cases c : r.2 x = none
  swap
  · rw [ind_pos (show x ∈ Tab.dom r.2 from c)]; exact (mean_ind_le_one _ _).trans le_self_add
  rw [roH_none c, mean_map]
  refine le_trans ?_ le_add_self
  have d1 : (insert x (Tab.dom r.2)).encard ≤ N := (Set.encard_insert_le _ _).trans s1
  rw [two_mul]
  refine le_trans ?_ (add_le_add (mean_take_place (w1Encode w1) _ N d1) (mean_take_place [] _ N ((heads_le _).trans s0)))
  rw [← mean_add]
  refine mean_mono _ fun v _ => ?_
  by_cases c1 : take 64 v ++ w1Encode w1 ∈ insert x (Tab.dom r.2)
  · rw [ind_pos c1]; exact (ind_le_one _).trans le_self_add
  by_cases c2 : take 64 v ++ [] ∈ heads r.2
  · rw [ind_pos c2]; exact (ind_le_one _).trans le_add_self
  rw [List.append_nil] at c2
  rw [ind_neg (not_not.2 ?_)]; · exact zero_le
  have ne : pk.encode ≠ x := fun e => Option.some_ne_none r.1 (k0.symm.trans ((congrArg r.2 e).trans c))
  unfold New Alone; dsimp only
  refine ⟨?_, fun y v' e e' => c2 ⟨y, v', kU y v' e, e'⟩, r.1, v, ?_, update_self .., rfl, fun y v' e e' => ?_⟩
  · show update r.2 x (some v) (take 64 v ++ w1Encode w1) = none
    rw [update_of_ne fun e => c1 (.inl e)]
    by_contra e; exact c1 (.inr e)
  · show update r.2 x (some v) pk.encode = _
    rw [update_of_ne ne, k0]
  · by_contra e''
    exact c2 ⟨y, v', (update_of_ne e'' (some v) r.2).symm.trans e, e'⟩
/-- The binding lemma for two tables of set points with one laid table. -/
theorem rce_salted {tb tb' : Bytes → Option Out} {T T' : Tb} (h : atop tb T = atop tb' T') (pk : PK) (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) {N : ℕ} (hU : Tab.size (atop tb T) + 2 ≤ N) :
    RCe (fun r r' => r.1 = r'.1 ∧ atop tb r.2 = atop tb' r'.2 ∧
        (r.1, atop tb r.2) ∈ (lawWith roH (salted call pk msg) (atop tb T)).support ∧
        New (atop tb T) pk msg w1 (r.1, atop tb r.2)) (N / 2 ^ 384 + 2 * (N / 2 ^ 512))
      (salted (look tb) pk msg) (salted (look tb') pk msg) T T' := by
  rw [← via_salted (look tb), ← via_salted (look tb')]
  exact rce_over h _ (binding_rare pk msg w1 hU)
end Freshet.Core.Late
