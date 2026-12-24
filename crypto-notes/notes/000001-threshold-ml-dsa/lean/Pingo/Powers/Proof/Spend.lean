import Pingo.Powers.Proof.Truths
import Pingo.Powers.Proof.Words
/-! The chance that a send finds a word above `P`, or that Verdict completes at a root (Lemma H6 (d)). -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} {s : Mid G} {i : G.Party} {ν : G.Nonce}

/-- The game may have read the secrets and masks under the name. -/
def Touched (s : Mid G) (pid : G.Dg) : Prop := s.runs.Passed pid ∨ ∃ x, G.parse x = none ∧ s.tab (.name x) = some pid

/-- The cells under such names. -/
def touch (s : Mid G) (q : G.Label × G.Group) : Prop :=
  ∃ pid, Touched s pid ∧ ((∃ p, q.1 = .secret pid p) ∨ ∃ r p, q.1 = .mask pid r p)

theorem touched_mono (hs : Inv s) {ρ : Rules G} {c : G.Call} {o : Call.Ans G c × Mid G} (ho : o ∈ (gen ρ c s).support)
    {pid : G.Dg} (h : Touched s pid) : Touched o.2 pid := by
  have := hs.shape ho
  have set : ∀ {i ν x}, (∀ p o, s.runs i ν ≠ .passed p o) → s.runs.Passed pid → (s.runs.set i ν x).Passed pid :=
    fun k ⟨i', ν', o, e⟩ => ⟨i', ν', o, by rwa [set_ne _ _ (by rintro ⟨rfl, rfl⟩; exact k _ _ e)]⟩
  generalize o.2 = s' at this
  cases this with
  | table T e => exact h.imp_right fun ⟨x, a, b⟩ => ⟨x, a, e _ _ b⟩
  | fix k e => exact h
  | draw i ν a b c => exact h.imp_left (set fun _ _ k => by rw [a] at k; cases k)
  | stop T i ν e a => exact h.imp (set a) fun ⟨x, a, b⟩ => ⟨x, a, e _ _ b⟩
  | send T i ν h' o e a b => exact h.imp (set a.not_done) fun ⟨x, a, b⟩ => ⟨x, a, e _ _ b⟩
  | pass i ν L j v y a b c => exact h.imp_left (set fun _ _ k => by rw [a] at k; cases k)

theorem map_loc {α β : Type} (p : PMF α) {f f' : α → β} {r : β} (h : ∀ a ∈ p.support, f a = r ∨ f' a = r → f a = f' a) :
    p.map f r = p.map f' r := by
  rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
  exact mean_congr _ fun a ha => ind_congr ⟨fun k => h a ha (.inl k) ▸ k, fun k => (h a ha (.inr k)).trans k⟩

theorem pure_loc {β : Type} {a a' r : β} (h : a = r ∨ a' = r → a = a') : PMF.pure a r = PMF.pure a' r := by
  simpa only [PMF.pure_map] using map_loc (.pure ()) (f := fun _ => a) (f' := fun _ => a') fun _ _ => h

/-- Calls at which the host reads the rule for sums alone. -/
def Blind : G.Call → Prop
  | .verdict .. | .pieces .. | .plain .. => False
  | _ => True

theorem gen_blind (ρ : Rules G) {c : G.Call} (h : Blind c) : gen ρ c s = gen ⟨ρ.sum, 0, 0⟩ c s := by
  cases c <;> first | exact h.elim | rfl

theorem gen_loc {t t' : G.Table} (c : G.Call) (r : Call.Ans G c × Mid G) (h : ∀ ℓ A, touch r.2 (ℓ, A) → t ℓ A = t' ℓ A) :
    gen (simRules t) c s r = gen (simRules t') c s r := by
  have sec : ∀ pid, Touched r.2 pid → ∀ p, mix t.secrets s.table.secrets (pid, p) = mix t'.secrets s.table.secrets (pid, p) :=
    fun pid k p => funext fun A => by simp only [mix, Table.secrets, h _ A ⟨pid, k, .inl ⟨p, rfl⟩⟩]
  cases c with
  | verdict i ν y =>
    simp only [gen]
    split
    · next L j v hl =>
      split_ifs
      · rfl
      · refine pure_loc fun k => ?_
        have tp : Touched r.2 v.pid := by rcases k with rfl | rfl <;> exact .inl ⟨i, ν, _, set_self ..⟩
        have : (simRules t).pts s.table L v = (simRules t').pts s.table L v := by
          have e : ∀ l, points L l (mix t s.table) v.pid = points L l (mix t' s.table) v.pid := fun l =>
            inputs_congr _ (sec _ tp) fun r p => funext fun A => by simp only [mix, h _ A ⟨_, tp, .inr ⟨r, p, rfl⟩⟩]
          funext l a u
          simp only [simRules, namedPts, issued, named, mix_secrets, sec _ tp, e]
        rw [this]
      · rfl
    · rfl
  | pieces A pid =>
    refine pure_loc fun k => ?_
    split_ifs with p
    · have tp : Touched r.2 pid := by rcases k with rfl | rfl <;> exact .inl p
      simp only [simRules, sec _ tp]
    · rfl
  | plain A x =>
    refine map_loc _ fun a ha k => ?_
    split_ifs with p
    · have tp : Touched r.2 a.1 := by rcases k with rfl | rfl <;> exact .inr ⟨x, p.2, ro_holds ha⟩
      simp only [simRules, sec _ tp]
    · rfl
  | _ => rw [gen_blind (simRules t) (by exact trivial), gen_blind (simRules t') (by exact trivial)]; rfl

/-- The sends that a run has still to make. -/
def rem : G.Run → ℕ
  | .drawn => 32
  | .live _ _ v => 31 - v.len
  | _ => 0

/-- The sends that all runs have still to make. -/
def left (r : G.Runs) : ℕ := ∑ p : G.Party × G.Nonce, rem (r p.1 p.2)

theorem left_set (r : G.Runs) (i : G.Party) (ν : G.Nonce) (x : G.Run) : left (r.set i ν x) + rem (r i ν) = left r + rem x := by
  unfold left
  rw [← add_sum_erase _ _ (mem_univ (i, ν)), ← add_sum_erase _ (fun p : G.Party × G.Nonce => rem (r p.1 p.2)) (mem_univ (i, ν)),
    set_self, sum_congr rfl fun p hp => by rw [set_ne _ _ fun k => ne_of_mem_erase hp (Prod.ext k.1 k.2)]]
  ring

theorem Ready.left {h : Entry G} (hr : Ready s i ν h) (l : G.Log) : left (s.after i ν h l).runs + 1 ≤ left s.runs := by
  have := left_set s.runs i ν (.live h.L h.j h.v)
  have le := hr.chain.len_le
  rcases hr.next with ⟨a, -, b⟩ | ⟨r, b, a, -⟩ <;> rw [a] at this <;> simp only [rem, Mid.after] at this ⊢
  · omega
  · rw [cut_len (by omega)] at this; omega

theorem Ready.new {h : Entry G} (hr : Ready s i ν h) : s.hist i ν ≠ some h := fun e => by
  rcases hr.next with ⟨-, a, -⟩ | ⟨r, b, -, a⟩ <;> rw [a] at e
  · cases e
  · have := congrArg (·.v.len) (Option.some.inj e)
    simp only [cut_len (show r ≤ h.v.len by omega)] at this
    omega

/-- A step is a send, or it keeps the history and adds no send but by a draw. -/
theorem step_cases (hs : Inv s) {ρ : Rules G} {c : G.Call} {o : Call.Ans G c × Mid G} (ho : o ∈ (gen ρ c s).support) :
    (c.draws = false ∧ (∀ ρ', gen ρ' c s = gen ⟨ρ'.sum, 0, 0⟩ c s) ∧ ∃ T i ν h l, Ready (s.at T) i ν h ∧ o.2 = (s.at T).after i ν h l) ∨
    (o.2.hist = s.hist ∧ left o.2.runs ≤ left s.runs + 32 * c.draws.toNat) := by
  have stop : ∀ i ν x, rem x = 0 → left (s.runs.set i ν x) ≤ left s.runs := fun i ν x e => by
    have := left_set s.runs i ν x; omega
  by_cases d : c.draws = true
  · cases c <;> cases d
    next i =>
    simp only [gen] at ho
    split_ifs at ho
    · obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      refine .inr ⟨rfl, ?_⟩
      have := left_set s.runs i ν .drawn
      simp only [Call.draws, Bool.toNat_true]
      split_ifs
      · simp only [rem] at this ⊢; omega
      · omega
    · rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact .inr ⟨rfl, Nat.le_add_right ..⟩
  have sh := hs.shape ho
  have key : o.2.hist ≠ s.hist → ∀ ρ', gen ρ' c s = gen ⟨ρ'.sum, 0, 0⟩ c s := fun ne ρ' => by
    cases c with
    | verdict i ν y =>
      refine absurd ?_ ne
      simp only [gen] at ho
      split at ho
      · split_ifs at ho <;> rw [(PMF.mem_support_pure_iff _ _).1 ho] <;> rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 ho]
    | pieces A pid => exact absurd (by rw [(PMF.mem_support_pure_iff _ _).1 ho]) ne
    | plain A x => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact absurd rfl ne
    | _ => rfl
  have nd : ∀ i ν, s.runs i ν = .unused → o.2.runs i ν ≠ .drawn := fun i ν u e => by
    cases c with
    | draw _ => exact d rfl
    | hash z => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; cases u.symm.trans e
    | plain A x => obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; cases u.symm.trans e
    | fix k =>
      rw [(PMF.mem_support_pure_iff _ _).1 ho] at e
      split_ifs at e <;> cases u.symm.trans e
    | result _ _ => rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases u.symm.trans e
    | pieces _ _ => rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases u.symm.trans e
    | start i' ν' x =>
      simp only [gen] at ho
      split_ifs at ho
      · split at ho
        · rw [(PMF.mem_support_pure_iff _ _).1 ho] at e
          simp only [Mid.stop, Runs.set] at e; split_ifs at e; cases u.symm.trans e
        · obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
          obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
          obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
          simp only [Mid.after, Runs.set] at e; split_ifs at e; cases u.symm.trans e
      · rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases u.symm.trans e
    | reply i' ν' x =>
      simp only [gen] at ho
      split at ho
      · split_ifs at ho
        · obtain ⟨r, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
          split at ho
          · rw [(PMF.mem_support_pure_iff _ _).1 ho] at e
            simp only [Mid.stop, Runs.set] at e; split_ifs at e; cases u.symm.trans e
          · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
            simp only [Mid.after, Runs.set] at e; split_ifs at e; cases u.symm.trans e
        · rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases u.symm.trans e
      · rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases u.symm.trans e
    | verdict i' ν' y =>
      simp only [gen] at ho
      split at ho
      · split_ifs at ho <;> rw [(PMF.mem_support_pure_iff _ _).1 ho] at e
        · cases u.symm.trans e
        all_goals simp only [Mid.stop, Mid.pass, Runs.set] at e; split_ifs at e; cases u.symm.trans e
      · rw [(PMF.mem_support_pure_iff _ _).1 ho] at e; cases u.symm.trans e
  generalize o.2 = s' at sh key nd ⊢
  cases sh with
  | table T e => exact .inr ⟨rfl, Nat.le_add_right ..⟩
  | fix k e => exact .inr ⟨rfl, Nat.le_add_right ..⟩
  | draw i ν a b c => exact absurd (set_self ..) (nd i ν a)
  | stop T i ν e a => exact .inr ⟨rfl, (stop i ν _ rfl).trans (Nat.le_add_right ..)⟩
  | send T i ν h o e a b =>
    exact .inl ⟨Bool.eq_false_iff.2 d, key fun k => a.new ((congrFun₂ k i ν).symm.trans (hist_self ..)), T, i, ν, h, _, a, rfl⟩
  | pass i ν L j v y a b c => exact .inr ⟨rfl, (stop i ν _ rfl).trans (Nat.le_add_right ..)⟩

/-- The price of one send. -/
def price : ℝ≥0∞ := 2 ^ 21 * 19 / 2 ^ 255 + 32 / 2 ^ 254

theorem Ready.untouched {h : Entry G} {T : Tb G} (hs : Inv (s.at T)) (hr : Ready (s.at T) i ν h)
    (e : ∀ z a, s.tab z = some a → T z = some a) : ¬ Touched s h.v.pid := by
  rintro (k | ⟨x, a, b⟩)
  · exact hr.not_passed hs k
  · obtain ⟨list, hp⟩ := hr.chain.parse
    obtain rfl : x = h.x := Hash.name.inj (hs.clean _ _ _ _ (e _ _ b) hr.chain.name rfl)
    rw [a] at hp; cases hp

theorem tableOf_congr (pr : G.Printed) {ω ω' : Cells G} {ℓ : G.Label} {A : G.Group} (h : ω (ℓ, A) = ω' (ℓ, A)) :
    tableOf pr ω ℓ A = tableOf pr ω' ℓ A :=
  @if_congr _ _ _ (_) (_) _ _ _ _ (by unfold Fine; rw [h]) (congrArg Prod.snd h) (congrArg (fun x => G.red x.1) h)

theorem spend (ok : G.Ok) (pr : G.Printed) {α : Type} (A : Prog G.Call (Call.Ans G) α) {N : ℕ} (hN : A.Calls Call.draws N) :
    mean (unif (Cells G)) (fun ω => val (gen (simRules (tableOf pr ω))) (gate Inv (Sound (Fine pr ω) (tableOf pr ω).secrets))
      (fun _ => 0) A (Mid.first G)) ≤ (32 * N : ℕ) * price := by
  refine (cells (h := fun ω => gen (simRules (tableOf pr ω))) (S := fun ω => Sound (Fine pr ω) (tableOf pr ω).secrets) touch
    (fun ω c s r hs hr q ⟨pid, a, b⟩ => ⟨pid, touched_mono hs hr a, b⟩)
    (fun ω ω' c s r _ k => gen_loc c r fun ℓ A a => tableOf_congr pr (k _ a))
    (Φ := fun s n => (left s.runs + 32 * n : ℕ) * price) (fun c s ω₀ n hn hs => ?_) (fun _ => zero_le) A hN Inv.first
    (by rintro q ⟨pid, ⟨_, _, _, k⟩ | ⟨_, -, k⟩, -⟩ <;> cases k)).trans ?_
  swap
  · rw [show left (Mid.first G).runs = 0 from sum_eq_zero fun _ _ => rfl, zero_add,
      mean_congr _ fun ω _ => val_drop_zero _ _ _ _, mean_const, zero_add]
  have quiet : ∀ ω (o : Call.Ans G c × Mid G), o ∈ (gen (simRules (tableOf pr ω)) c s).support → o.2.hist = s.hist →
      left o.2.runs ≤ left s.runs + 32 * c.draws.toNat →
      ind (Inv o.2) * (ind (Sound (Fine pr ω) (tableOf pr ω).secrets s ∧ ¬ Sound (Fine pr ω) (tableOf pr ω).secrets o.2) +
        (left o.2.runs + 32 * (n - c.draws.toNat) : ℕ) * price) ≤ (left s.runs + 32 * n : ℕ) * price := fun ω o ho e le => by
    by_cases a : Inv o.2
    · rw [ind_pos a, one_mul, ind_neg, zero_add]
      · exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
      · rintro ⟨b, b'⟩
        obtain ⟨T, i, ν, h, l, k1, k2, -⟩ := b.step hs ho a.clean b'
        exact k1.new ((congrFun₂ e i ν).symm.trans (k2 ▸ hist_self ..))
    · rw [ind_neg a, zero_mul]; exact zero_le
  by_cases blind : ∀ ρ' : Rules G, gen ρ' c s = gen ⟨ρ'.sum, 0, 0⟩ c s
  · have same : ∀ ω, gen (simRules (tableOf pr ω)) c s = gen (simRules 0) c s := fun ω => (blind _).trans (blind (simRules 0)).symm
    simp only [same] at quiet ⊢
    rw [mean_comm]
    refine mean_le _ fun o ho => ?_
    rcases step_cases hs ho with ⟨d, -, T, i, ν, h, l, k1, k2⟩ | ⟨a, b⟩
    · by_cases a : Inv o.2
      · simp only [ind_pos a, one_mul, d, Bool.toNat_false, Nat.sub_zero]
        rw [mean_add_const]
        have ext : ∀ z b, s.tab z = some b → T z = some b := fun z b k => by
          have sh := hs.shape ho
          have : o.2.tab = T := by rw [k2]; rfl
          rw [← this]
          generalize o.2 = s' at sh
          cases sh <;> first | exact k | (apply_assumption; exact k)
        have cl : Clean T := by have := a.clean; rwa [k2] at this
        have un := k1.untouched (hs.at ext cl) ext
        refine le_trans (add_le_add_left (le_trans (mean_ind_mono _ (E' := fun ω =>
          Flawed (Fine pr (graft (touch s) ω₀ ω)) h.L h.j h.v ∨
            Root (mix (tableOf pr (graft (touch s) ω₀ ω)).secrets s.table.secrets) l h.L h.v) ?_)
          ((mean_ind_or_le ..).trans (add_le_add (flawed_le pr _ ?_ ?_ ω₀) (root_le ok pr _ ?_ ω₀ _ l)))) _) ?_
        · rintro ω - ⟨b, b'⟩
          obtain ⟨T', i', ν', h', l', m1, m2, -, m3⟩ := b.step hs ho a.clean b'
          obtain rfl : l' = l := congrArg Mid.log (m2.symm.trans k2)
          obtain rfl : h' = h := by
            have e := congrFun₂ (congrArg Mid.hist (m2.symm.trans k2)) i' ν'
            rw [hist_self] at e
            by_cases z : i' = i ∧ ν' = ν
            · obtain ⟨rfl, rfl⟩ := z; rw [hist_self] at e; exact Option.some.inj e
            · rw [hist_ne _ _ z] at e; exact absurd e.symm m1.new
          exact m3.imp_right And.right
        · rintro ℓ A b ⟨pid, -, ⟨p, rfl⟩ | ⟨r, p, rfl⟩⟩ <;> exact b
        · rintro r p A ⟨pid, b, ⟨_, e⟩ | ⟨_, _, e⟩⟩ <;> cases e; exact un b
        · rintro p A ⟨pid, b, ⟨_, e⟩ | ⟨_, _, e⟩⟩ <;> cases e; exact un b
        · have := k1.left l
          rw [← k2] at this
          calc price + (left o.2.runs + 32 * n : ℕ) * price = (left o.2.runs + 32 * n + 1 : ℕ) * price := by push_cast; ring
            _ ≤ _ := mul_le_mul_left (Nat.cast_le.2 (by have : left o.2.runs + 1 ≤ left s.runs := this; omega)) _
      · simp only [ind_neg a, zero_mul, mean_const, zero_le]
    · exact mean_le _ fun ω _ => quiet _ o ho a b
  · refine mean_le _ fun ω _ => mean_le _ fun o ho => ?_
    rcases step_cases hs ho with ⟨-, k, -⟩ | ⟨a, b⟩
    · exact absurd k blind
    · exact quiet _ o ho a b

end Pingo.Powers.Proof
