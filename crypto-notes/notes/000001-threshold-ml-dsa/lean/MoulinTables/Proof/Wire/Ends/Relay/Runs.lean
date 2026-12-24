import MoulinTables.Proof.Wire.Ends.Relay.Book

/-! # One call in three runs: on the ideal steps, on messages, and in the translator's copy -/
noncomputable section
namespace MoulinTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} (g : Bytes → Out) (C F : Finset p.Party) (Q : ℕ) (key : Key)

/-- The answers that the copy of the book gets. -/
def echoed : (x : Call p) → x.Reply → Answers p
  | .key, r, .key, V => .pure (r, V)
  | _, _, .plus κ l i, V => Vault.answer key (.plus κ l i) V
  | _, _, y, V => .pure (blank y, V)
theorem echoed_plus (x : Call p) (r κ l i V) : echoed key x r (.plus κ l i) V = Vault.answer key (.plus κ l i) V := by cases x <;> rfl
/-- The same coins have records. -/
def Same (ρ ρ' : Name → Option (Record p)) : Prop := ∀ n, ρ n = none ↔ ρ' n = none
/-- A message is sent in both runs or in neither. -/
def Shape : (x : Call p) → x.Reply → x.Reply → Prop
  | .list .., r, r' => r = none ↔ r' = none
  | .step .., r, r' => r = none ↔ r' = none
  | _, _, _ => True
/-- The outcomes `t` on the ideal steps and `h` on messages, from the desk's book `B`. -/
structure Paired (x : Call p) (B : Book p) (t h : (x.Reply × Book p) × Vault p) : Prop where
  vault : h.2 = t.2
  book : ∃ ρ, h.1.2 = swap t.1.2 ρ ∧ Same ρ t.1.2.records
  copy : ∃ r, lawWith (beside g (echoed key x t.1.1)) (Book.step C F Q x B) t.2 = .pure ((r, h.1.2), t.2) ∧ (if Late x then r else t.1.1) = h.1.1
  shape : Shape x t.1.1 h.1.1
/-- Both runs come from one draw. -/
def Joint (x : Call p) (B : Book p) (ρ : Name → Option (Record p)) (V : Vault p) : Prop :=
  ∃ (β : Type) (ν : PMF β) (t h : β → (x.Reply × Book p) × Vault p), lawWith (beside g (Vault.answer key)) (Book.step C F Q x B) V = ν.map t ∧
    lawWith (beside g (half key)) (Book.step C F Q x (swap B ρ)) V = ν.map h ∧ ∀ b ∈ ν.support, Paired g C F Q key x (swap B ρ) (t b) (h b)

variable {g C F Q key} {B : Book p} {ρ : Name → Option (Record p)} (hk : ∀ k ∈ B.key, k = key.pub) (hρ : Same ρ B.records)
theorem half_plain {x : Call p} (hx : Blind x) (hc : ∀ a s, x ≠ .commit a s) (V) :
    lawWith (beside g (half key)) (Book.step C F Q x B) V = lawWith (beside g (Vault.answer key)) (Book.step C F Q x B) V := by
  have v {α : Type} (y : Ask p) (hy : Stays y) (f : y.Reply → α) :
      lawWith (beside g (half key)) (f <$> vault y) V = lawWith (beside g (Vault.answer key)) (f <$> vault y) V := by
    rw [lawWith_map, lawWith_map, law_vault, law_vault, half, if_pos hy]
  unfold Book.step
  cases B.key with
  | none => cases x <;> first | rfl | (dsimp only; split_ifs; exacts [rfl, v _ rfl _])
  | some k =>
    cases x with
    | list | step | ask | reclaim => exact hx.elim
    | commit => exact (hc _ _ rfl).elim
    | plus => exact v _ rfl _
    | nonce | kit | coin => simp only [act]; split_ifs; exacts [rfl, v _ rfl _]
    | _ => rfl
theorem echo_plain {x : Call p} (hx : Blind x) (V) {o} (ho : o ∈ (lawWith (beside g (Vault.answer key)) (Book.step C F Q x B) V).support) :
    o.1.2.records = B.records ∧ ∃ r, lawWith (beside g (echoed key x o.1.1)) (Book.step C F Q x B) o.2 = .pure ((r, o.1.2), o.2) := by
  have ret {α : Type} {a : α} {o : α × Vault p} (e : o ∈ (lawWith (beside g (Vault.answer key)) (pure a) V).support) : o = (a, V) :=
    (PMF.mem_support_pure_iff ..).1 e
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {o : α × Vault p} (e : o ∈ (lawWith (beside g (Vault.answer key)) (f <$> vault z) V).support) :
      ∃ r ∈ (Vault.answer key z V).support, o = (f r.1, r.2) := by
    rw [lawWith_map, law_vault] at e
    obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
    exact ⟨r, a, b.symm⟩
  have out {α : Type} {z : Ask p} {f : z.Reply → α} {r y W} (e : echoed key x r z W = .pure (y, W)) :
      lawWith (beside g (echoed key x r)) (f <$> vault z) W = .pure (f y, W) := by rw [lawWith_map, law_vault, e, PMF.pure_map]
  unfold Book.step at ho ⊢
  cases hB : B.key with
  | none =>
    rw [hB] at ho
    cases x with
    | key =>
      dsimp only at ho ⊢
      split_ifs at ho ⊢
      · rw [ret ho]; exact ⟨rfl, _, rfl⟩
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨rfl, _, out rfl⟩
    | _ => rw [ret ho]; exact ⟨rfl, _, rfl⟩
  | some k =>
    rw [hB] at ho
    cases x with
    | list | step | ask | reclaim => exact hx.elim
    | plus κ l i =>
      obtain ⟨r, a, rfl⟩ := ask ho
      exact ⟨rfl, _, out ((echoed_plus ..).trans (plus_again key (plus_grown key a).2))⟩
    | nonce | kit | coin =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · rw [ret ho]; exact ⟨rfl, _, rfl⟩
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨rfl, _, out rfl⟩
    | commit =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨rfl, _, out rfl⟩
      · rw [ret ho]; exact ⟨rfl, _, rfl⟩
    | hold | take => rw [ret ho]; exact ⟨by dsimp only; split_ifs <;> rfl, _, rfl⟩
    | spend => rw [ret ho]; exact ⟨by dsimp only; split <;> rfl, _, rfl⟩
    | _ => rw [ret ho]; exact ⟨rfl, _, rfl⟩
include hρ in
theorem joint_plain {x : Call p} (hx : Blind x) (hc : ∀ a s, x ≠ .commit a s) (V) : Joint g C F Q key x B ρ V := by
  refine ⟨_, _, id, fun o => ((o.1.1, swap o.1.2 ρ), o.2), (PMF.map_id _).symm, ?_, fun o ho => ?_⟩
  · rw [step_swap C F F Q hx, lawWith_map, half_plain hx hc]
  · obtain ⟨e, r, a⟩ := echo_plain hx V ho
    have l : Late x = false := by cases x <;> first | rfl | exact hx.elim
    refine ⟨rfl, ⟨ρ, rfl, e ▸ hρ⟩, ⟨r, ?_, by simp [l]⟩, by cases x <;> first | trivial | exact hx.elim⟩
    rw [step_swap C F F Q hx, lawWith_map]
    exact (congrArg (PMF.map _) a).trans (PMF.pure_map ..)
theorem Same.update (h : Same ρ B.records) (n) (r r' : Record p) : Same (update ρ n (some r')) (update B.records n (some r)) := fun m => by
  by_cases e : m = n
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]; exact h m
include hρ in
theorem joint_list (j l V) : Joint g C F Q key (.list j l) B ρ V := by
  have one (t h : (Option (Option Toss) × Book p) × Vault p)
      (a : lawWith (beside g (Vault.answer key)) (Book.step C F Q (.list j l) B) V = .pure t)
      (b : ∀ ans : Answers p, ans (.complete l) V = .pure (0, V) → lawWith (beside g ans) (Book.step C F Q (.list j l) (swap B ρ)) V = .pure h)
      (v : t.2 = V ∧ h.2 = V) (c : ∃ ρ, h.1.2 = swap t.1.2 ρ ∧ Same ρ t.1.2.records) (d : t.1.1 = none ↔ h.1.1 = none) :
      Joint g C F Q key (.list j l) B ρ V :=
    ⟨Unit, .pure (), fun _ => t, fun _ => h, by rw [a, PMF.pure_map], by rw [b _ rfl, PMF.pure_map], fun _ _ =>
      ⟨v.2.trans v.1.symm, c, ⟨h.1.1, by rw [v.1, b _ rfl, ← v.2], rfl⟩, d⟩⟩
  cases hB : B.key with
  | none =>
    exact one ((none, B), V) ((none, swap B ρ), V) (by simp only [Book.step, hB]; rfl)
      (fun _ _ => by simp only [Book.step, show (swap B ρ).key = none from hB]; rfl) ⟨rfl, rfl⟩ ⟨ρ, rfl, hρ⟩ Iff.rfl
  | some k =>
    have hB' : (swap B ρ).key = some k := hB
    by_cases u : l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
        B.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, B.mark j y = some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit
    · by_cases w : (B.listed j l).Agreed C l.base
      · refine one ((some (some (V.coins l.coin)), { (B.listed j l).note l.coin { list := l, toss := V.coins l.coin } with signed := l.msg :: B.signed }), V)
          ((some (some 0), { ((swap B ρ).listed j l).note l.coin { list := l, toss := 0 } with signed := l.msg :: B.signed }), V) ?_ (fun ans e => ?_)
          ⟨rfl, rfl⟩ ⟨_, rfl, hρ.update _ _ _⟩ (by simp)
        · simp only [Book.step, hB, act]; erw [if_pos u, if_pos w]; rw [lawWith_map, law_vault]; exact PMF.pure_map ..
        · simp only [Book.step, hB', act]; erw [if_pos u, if_pos w]; rw [lawWith_map, law_vault, e]; exact PMF.pure_map ..
      · refine one ((some none, B.listed j l), V) ((some none, (swap B ρ).listed j l), V) ?_ (fun ans e => ?_) ⟨rfl, rfl⟩ ⟨ρ, rfl, hρ⟩ Iff.rfl
        · simp only [Book.step, hB, act]; erw [if_pos u, if_neg w]; rfl
        · simp only [Book.step, hB', act]; erw [if_pos u, if_neg w]; rfl
    · refine one ((none, B), V) ((none, swap B ρ), V) ?_ (fun ans e => ?_) ⟨rfl, rfl⟩ ⟨ρ, rfl, hρ⟩ Iff.rfl
      · simp only [Book.step, hB, act]; erw [if_neg u]; rfl
      · simp only [Book.step, hB', act]; erw [if_neg u]; rfl
include hρ in
theorem finish_swap (ans ans' j n o toss reply more picks) :
    let t := finish C ans B j n o toss reply more picks; let h := finish C ans' (swap B ρ) j n o toss reply more picks
    (∃ ρ, h.2 = swap t.2 ρ ∧ Same ρ t.2.records) ∧ (t.1 = none ↔ h.1 = none) := by
  simp only [finish]
  by_cases a : none ∈ picks
  · rw [if_pos a, if_pos a]; exact ⟨⟨ρ, rfl, hρ⟩, Iff.rfl⟩
  rw [if_neg a, if_neg a, show (swap B ρ).records n = ρ n from rfl]
  have := hρ n
  cases e : B.records n with
  | none => rw [this.2 e]; exact ⟨⟨ρ, rfl, hρ⟩, Iff.rfl⟩
  | some r =>
    obtain ⟨r', e'⟩ := Option.ne_none_iff_exists'.1 (mt this.1 (by simp [e]))
    rw [e']; dsimp only [Option.elim]
    by_cases b : (B.stepped j n o toss reply more (picks.filterMap id)).Agreed C (next o toss reply more)
    · erw [if_pos b, if_pos b]; exact ⟨⟨_, rfl, hρ.update _ _ _⟩, by simp⟩
    · erw [if_neg b, if_neg b]; exact ⟨⟨ρ, rfl, hρ⟩, Iff.rfl⟩
include hk hρ in
theorem joint_step (j n toss reply more V) : Joint g C F Q key (.step j n toss reply more) B ρ V := by
  by_cases u : B.key ≠ none ∧ ∃ o, B.lists j n = some o ∧ Steps o reply more
  · obtain ⟨u, o, ho, hd⟩ := u
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 u
    obtain rfl := hk k e
    have z (ans : Answers p) (hp) (hm : ∀ a κ c V, ans (.mask a κ c) V = .pure (0, V)) (V) :=
      law_step g C F Q key (h := ans) hp (ans := fun _ _ _ _ => 0) hm (B := swap B ρ) e ho toss reply more V hd
    refine ⟨_, _, _, _, law_step g C F Q key (fun _ _ _ _ => rfl) (ans := fun V a κ c => statistic key.2 (V.nonces a) c + (V.kits κ).mask)
      (fun _ _ _ _ => rfl) e ho toss reply more V hd, z (half key) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) V, fun b hb => ?_⟩
    obtain ⟨-, l, f⟩ := picks_run (fair_true key) _ _ _ _ _ hb
    have := finish_swap (C := C) hρ (fun a κ c => statistic key.2 (b.2.nonces a) c + (b.2.kits κ).mask) (fun _ _ _ => 0) j n o toss reply more b.1
    refine ⟨rfl, this.1, ⟨_, ?_, rfl⟩, this.2⟩
    rw [z (echoed key _ _) (echoed_plus key _ _) (fun _ _ _ _ => rfl), picks_again g key (fun _ _ _ _ => rfl) _ _ _ _ hd.2.1 l f, PMF.pure_map]
  · have r (B' : Book p) (a : B'.key = B.key) (b : B'.lists = B.lists) : Book.step C F Q (.step j n toss reply more) B' = pure (none, B') := by
      by_cases e : B.key = none
      · simp only [Book.step, a, e]; rfl
      · exact step_refused C F Q fun o ho hd => u ⟨e, o, b ▸ ho, hd⟩
    refine ⟨Unit, .pure (), fun _ => ((none, B), V), fun _ => ((none, swap B ρ), V), ?_, ?_, fun _ _ => ⟨rfl, ⟨ρ, rfl, hρ⟩, ⟨none, ?_, rfl⟩, Iff.rfl⟩⟩
    · rw [r B rfl rfl, PMF.pure_map]; rfl
    · rw [r (swap B ρ) rfl rfl, PMF.pure_map]; rfl
    · rw [r (swap B ρ) rfl rfl]; rfl
include hk hρ in
theorem joint {R : Rings p} {W : Desk R} {x : Call p} (hx : W.Admits x) (V) : Joint g C F Q key x B ρ V := by
  cases x with
  | commit | ask | reclaim => exact hx.elim
  | list => exact joint_list hρ ..
  | step => exact joint_step hk hρ ..
  | _ => exact joint_plain hρ (by trivial) (fun _ _ e => by cases e) V

end MoulinTables.Wire.Ends.Relay
