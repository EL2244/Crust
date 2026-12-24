import MoulinTables.Proof.Two.Wire.Ends.Relay.Book

/-! # One call in three runs: on the ideal steps, on messages, and in the translator's copy -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} (g : Bytes → Out) (C F : Finset p.Party) (Q : ℕ) (key : Key)

/-- The answers that the copy of the book gets. -/
def echoed (k : Option Public) : Answers p
  | .key, V => .pure (k, V)
  | .plus κ l i, V => Vault.answer key (.plus κ l i) V
  | y, V => .pure (blank y, V)
/-- The calls whose replies on messages are fixed values. -/
def Late : Call p → Bool | .list .. => true | _ => false
/-- A message is sent in both runs or in neither. -/
def Shape : (x : Call p) → x.Reply → x.Reply → Prop
  | .list .., r, r' => r = none ↔ r' = none
  | .step .., r, r' => r = r'
  | _, _, _ => True
/-- The outcomes `t` on the ideal steps and `h` on messages, from the desk's book `B`. -/
structure Paired (x : Call p) (B : Book p) (t h : (x.Reply × Book p) × Vault p) : Prop where
  vault : h.2 = t.2
  book : ∃ ρ, h.1.2 = swap t.1.2 ρ
  copy : ∃ r, lawWith (beside g (echoed key (keyIn x t.1.1))) (Book.step C F Q x B) t.2 = .pure ((r, h.1.2), t.2) ∧
    (if Late x then r else t.1.1) = h.1.1
  shape : Shape x t.1.1 h.1.1
/-- Both runs come from one draw. -/
def Joint (x : Call p) (B : Book p) (ρ : Name → Option (Record p)) (V : Vault p) : Prop :=
  ∃ (β : Type) (ν : PMF β) (t h : β → (x.Reply × Book p) × Vault p), lawWith (beside g (Vault.answer key)) (Book.step C F Q x B) V = ν.map t ∧
    lawWith (beside g (half key)) (Book.step C F Q x (swap B ρ)) V = ν.map h ∧ ∀ b ∈ ν.support, Paired g C F Q key x (swap B ρ) (t b) (h b)

variable {g C F Q key} {B : Book p} {ρ : Name → Option (Record p)} (hk : ∀ k ∈ B.key, k = key.pub)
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
    | attempt | coin => simp only [act]; split_ifs; exacts [rfl, v _ rfl _]
    | _ => rfl
theorem echo_plain {x : Call p} (hx : Blind x) (V) {o} (ho : o ∈ (lawWith (beside g (Vault.answer key)) (Book.step C F Q x B) V).support) :
    ∃ r, lawWith (beside g (echoed key (keyIn x o.1.1))) (Book.step C F Q x B) o.2 = .pure ((r, o.1.2), o.2) := by
  have ret {α : Type} {a : α} {o : α × Vault p} (e : o ∈ (lawWith (beside g (Vault.answer key)) (pure a) V).support) : o = (a, V) :=
    (PMF.mem_support_pure_iff ..).1 e
  have ask {α : Type} {z : Ask p} {f : z.Reply → α} {o : α × Vault p} (e : o ∈ (lawWith (beside g (Vault.answer key)) (f <$> vault z) V).support) :
      ∃ r ∈ (Vault.answer key z V).support, o = (f r.1, r.2) := by
    rw [lawWith_map, law_vault] at e
    obtain ⟨r, a, b⟩ := (PMF.mem_support_map_iff ..).1 e
    exact ⟨r, a, b.symm⟩
  have out {α : Type} {z : Ask p} {f : z.Reply → α} {r y W} (e : echoed key r z W = .pure (y, W)) :
      lawWith (beside g (echoed key r)) (f <$> vault z) W = .pure (f y, W) := by rw [lawWith_map, law_vault, e, PMF.pure_map]
  unfold Book.step at ho ⊢
  cases hB : B.key with
  | none =>
    rw [hB] at ho
    cases x with
    | key =>
      dsimp only at ho ⊢
      split_ifs at ho ⊢
      · rw [ret ho]; exact ⟨_, rfl⟩
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
    | _ => rw [ret ho]; exact ⟨_, rfl⟩
  | some k =>
    rw [hB] at ho
    cases x with
    | list | step | ask | reclaim => exact hx.elim
    | plus κ l i =>
      obtain ⟨r, a, rfl⟩ := ask ho
      exact ⟨_, out (plus_again key (plus_grown key a).2)⟩
    | attempt | coin =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · rw [ret ho]; exact ⟨_, rfl⟩
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
    | commit =>
      simp only [act] at ho ⊢
      split_ifs at ho ⊢
      · obtain ⟨r, -, rfl⟩ := ask ho; exact ⟨_, out rfl⟩
      · rw [ret ho]; exact ⟨_, rfl⟩
    | _ => rw [ret ho]; exact ⟨_, rfl⟩
theorem joint_plain {x : Call p} (hx : Blind x) (hc : ∀ a s, x ≠ .commit a s) (V) : Joint g C F Q key x B ρ V := by
  refine ⟨_, _, id, fun o => ((o.1.1, swap o.1.2 ρ), o.2), (PMF.map_id _).symm, ?_, fun o ho => ?_⟩
  · rw [step_swap C F F Q hx, lawWith_map, half_plain hx hc]
  · obtain ⟨r, a⟩ := echo_plain hx V ho
    have l : Late x = false := by cases x <;> first | rfl | exact hx.elim
    refine ⟨rfl, ⟨ρ, rfl⟩, ⟨r, ?_, by simp [l]⟩, by cases x <;> first | trivial | exact hx.elim⟩
    rw [step_swap C F F Q hx, lawWith_map]
    exact (congrArg (PMF.map _) a).trans (PMF.pure_map ..)
theorem joint_list (j l V) : Joint g C F Q key (.list j l) B ρ V := by
  have one (t h : (Option (Option Toss) × Book p) × Vault p)
      (a : lawWith (beside g (Vault.answer key)) (Book.step C F Q (.list j l) B) V = .pure t)
      (b : ∀ ans : Answers p, ans (.complete l) V = .pure (0, V) → lawWith (beside g ans) (Book.step C F Q (.list j l) (swap B ρ)) V = .pure h)
      (v : t.2 = V ∧ h.2 = V) (c : ∃ ρ, h.1.2 = swap t.1.2 ρ) (d : t.1.1 = none ↔ h.1.1 = none) :
      Joint g C F Q key (.list j l) B ρ V :=
    ⟨Unit, .pure (), fun _ => t, fun _ => h, by rw [a, PMF.pure_map], by rw [b _ rfl, PMF.pure_map], fun _ _ =>
      ⟨v.2.trans v.1.symm, c, ⟨h.1.1, by rw [v.1, b _ rfl, ← v.2], rfl⟩, d⟩⟩
  cases hB : B.key with
  | none =>
    exact one ((none, B), V) ((none, swap B ρ), V) (by simp only [Book.step, hB]; rfl)
      (fun _ _ => by simp only [Book.step, show (swap B ρ).key = none from hB]; rfl) ⟨rfl, rfl⟩ ⟨ρ, rfl⟩ Iff.rfl
  | some k =>
    have hB' : (swap B ρ).key = some k := hB
    by_cases u : Guard B j l
    · by_cases w : (B.listing j l).Agreed C { list := l }
      · refine one ((some (some (V.coins l.coin)), { (B.listing j l).note l.coin { list := l, toss := V.coins l.coin } with signed := l.msg :: B.signed }), V)
          ((some (some 0), { ((swap B ρ).listing j l).note l.coin { list := l, toss := 0 } with signed := l.msg :: B.signed }), V) ?_ (fun ans e => ?_)
          ⟨rfl, rfl⟩ ⟨_, rfl⟩ (by simp)
        · rw [step_list C F Q hB, if_pos u, if_pos w, lawWith_map, law_vault]; exact PMF.pure_map ..
        · rw [step_list C F Q hB']; erw [if_pos u, if_pos w]; rw [lawWith_map, law_vault, e]; exact PMF.pure_map ..
      · refine one ((some none, B.listing j l), V) ((some none, (swap B ρ).listing j l), V) ?_ (fun ans e => ?_) ⟨rfl, rfl⟩ ⟨ρ, rfl⟩ Iff.rfl
        · rw [step_list C F Q hB]; erw [if_pos u, if_neg w]; rfl
        · rw [step_list C F Q hB']; erw [if_pos u, if_neg w]; rfl
    · refine one ((none, B), V) ((none, swap B ρ), V) ?_ (fun ans e => ?_) ⟨rfl, rfl⟩ ⟨ρ, rfl⟩ Iff.rfl
      · rw [step_list C F Q hB]; erw [if_neg u]; rfl
      · rw [step_list C F Q hB']; erw [if_neg u]; rfl
theorem finish_swap (j n o toss more picks) :
    let t := finish C B j n o toss more picks; let h := finish C (swap B ρ) j n o toss more picks
    (∃ ρ, h.2 = swap t.2 ρ) ∧ t.1 = h.1 := by
  simp only [finish]
  by_cases a : none ∈ picks
  · rw [if_pos a, if_pos a]; exact ⟨⟨ρ, rfl⟩, rfl⟩
  rw [if_neg a, if_neg a]
  refine ⟨?_, rfl⟩
  rw [show (swap B ρ).records n = ρ n from rfl]
  cases B.records n <;> cases ρ n <;> simp only [Option.elim] <;> (try split_ifs) <;> exact ⟨_, rfl⟩
include hk in
theorem joint_step (j n toss more V) : Joint g C F Q key (.step j n toss more) B ρ V := by
  by_cases u : B.key ≠ none ∧ ∃ o, B.lists j n = some o ∧ o.sent + more ≤ o.view.list.positions.length ∧ 0 < more
  · obtain ⟨u, o, ho, hd⟩ := u
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 u
    obtain rfl := hk k e
    have z (ans : Answers p) (hp) (V) := law_step g C F Q key (h := ans) hp (B := swap B ρ) e ho toss more V hd
    refine ⟨_, _, _, _, law_step g C F Q key (fun _ _ _ _ => rfl) e ho toss more V hd, z (half key) (fun _ _ _ _ => rfl) V, fun b hb => ?_⟩
    obtain ⟨-, l, f⟩ := picks_run (fair_true key) _ _ _ _ _ hb
    have := finish_swap (C := C) (B := B) (ρ := ρ) j n o toss more b.1
    refine ⟨rfl, this.1, ⟨(finish C (swap B ρ) j n o toss more b.1).1, ?_, this.2⟩, this.2⟩
    rw [z (echoed key _) (fun _ _ _ _ => rfl), picks_again g key (fun _ _ _ _ => rfl) _ _ _ _ hd.1 l f, PMF.pure_map]
  · have r (B' : Book p) (a : B'.key = B.key) (b : B'.lists = B.lists) : Book.step C F Q (.step j n toss more) B' = pure (none, B') := by
      by_cases e : B.key = none
      · simp only [Book.step, a, e]; rfl
      · exact step_refused C F Q fun o ho hd => u ⟨e, o, b ▸ ho, hd⟩
    refine ⟨Unit, .pure (), fun _ => ((none, B), V), fun _ => ((none, swap B ρ), V), ?_, ?_, fun _ _ => ⟨rfl, ⟨ρ, rfl⟩, ⟨none, ?_, rfl⟩, rfl⟩⟩
    · rw [r B rfl rfl, PMF.pure_map]; rfl
    · rw [r (swap B ρ) rfl rfl, PMF.pure_map]; rfl
    · rw [r (swap B ρ) rfl rfl]; rfl
include hk in
theorem joint {R : Rings p} {W : Desk R} {x : Call p} (hx : W.Admits x) (V) : Joint g C F Q key x B ρ V := by
  cases x with
  | commit | ask | reclaim => exact hx.elim
  | list => exact joint_list ..
  | step => exact joint_step hk ..
  | _ => exact joint_plain (by trivial) (fun _ _ e => by cases e) V

end MoulinTables.Two.Wire.Ends.Relay
