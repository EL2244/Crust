import Rime.Estimates.Repair.Proof.KeyGeneration.DrawEarly
import Rime.Estimates.Repair.Proof.KeyGeneration.DrawMake
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
abbrev secretOf (C' : PieceSet G) (lv : ℕ) (s : Box' T) (ms : Party G → ℕ) (i : Party G) (seed : PieceSet G → Key) : Act T (List Key) :=
  seedsOf C' lv s (held i) (fun C => ((dealer C).map ms).getD 0) seed
theorem flat_length (l : List Key) : (flat l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [flat, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; rw [ih]; simp [B.bytes]; ring
theorem zero_atoms (s : Box' T) : Atoms ld 0 1 (tab T) (tab T) (ZeroAt s) s :=
  atoms_of_draw (by omega) (by omega) zero_base (zero_even s)
theorem zero_secret (ld : Party G) (s : Box' T) (ms i seed) : Cp (tab T) (tab T) True (fun _ _ => True) (ZeroAt s)
    (fun x u u' => ZeroAt s u u' ∧ x.length = secretLength i) (secretOf C' 0 s ms i seed) (secretOf C' 1 s ms i seed) := by
  have a := zero_atoms (ld := ld) s
  unfold secretOf seedsOf; exact cp_length fun C => cp_ite (fun _ => a.seed _ _ _ _ yes) fun _ => cp_same
theorem got_pure {α : Type} (a : α) : got (T := T) (some a) = pure a := rfl
theorem val_got {S α β : Type} (h : Host T S) (F : Option α → S → ℝ≥0∞) (o : Option β) (t : S) :
    (∀ f : β → Act T α, val h F (got o >>= f).run t = F none t) ∨ ∃ a, ∀ f : β → Act T α, (got o >>= f) = f a := by
  cases o with
  | none => exact .inl fun _ => val_pure ..
  | some a => exact .inr ⟨a, fun f => by rw [got_pure, pure_bind]⟩
theorem zero_close (s : Box' T) (i gid seed) : Stays (C' := C') (ld := ld) 0 1 (tab T) (tab T) ZeroAt (fun s => rest s.made)
    (Idle (tab T)) s (.close i gid seed) := fun t t' F F' r _ idle z e => by
  simp only [act, settled, le_refl, if_true, show ¬ 1 ≤ 0 by omega, if_false]
  rcases val_got (tab T) F s.star t with a | ⟨m, a⟩
  · rw [a, z]; exact zero_le
  rw [a, a, val_must, val_must]
  split
  swap; · rw [z]; exact zero_le
  rw [val_must, val_must]
  split
  swap; · rw [z]; exact zero_le
  rename_i g
  let out (mac : Dig) (y : Bytes) : Option (Box × Box' T) := some ((y, mac), { s with closed := (i, gid, mac) :: s.closed })
  let tail (x : List Key) : Act T (Box × Box' T) := do
    let mac ← up (cell (.seed i (.mac gid (number i) (flat x)))); must ((i, mac) ∉ s.pads)
    let y ← up (cell (.seed i (.box mac))); OptionT.mk (pure (out mac (xorBytes (flat x) y.bytes)))
  let P (u : Tab (Below T)) := avg (unif Dig) fun mac => avg (unif (B (32 * G.width))) fun y => F' (out mac (y.bytes.take (32 * secretLength i))) u
  have still : Idle (tab T) P := idle_avg _ fun _ => idle_avg _ fun _ => idle _
  calc _ = val (tab T) F (secretOf C' 0 s m i seed >>= tail).run t := by
        congr 2
    _ ≤ val (tab T) (fun _ u => P u + rest s.made) (secretOf C' 1 s m i seed).run t' := by
        rw [OptionT.run_bind, Option.elimM, val_bind]
        refine zero_secret ld s m i seed t t' _ _ r (fun _ u => (val_pure ..).trans (z u))
          (fun u _ _ => (val_pure ..).le.trans ((z u).le.trans zero_le)) fun x u u' ⟨r, len⟩ => ?_
        have n : u (.inr (.seed i (.mac gid (number i) (flat x)))) = none := by
          by_contra c; exact (r.known _ _ c).elim g.2.1 fun ⟨y, a, b⟩ => g.2.2 y a b
        refine (val_up ..).le.trans ((val_call _ (Sum.inr (Cell.seed i (.mac gid (number i) (flat x)))) ..).le.trans ((tabled_none n _).le.trans ?_))
        rw [← avg_const (unif Dig) (rest _), ← avg_add]
        refine avg_le_avg fun mac _ => (val_must ..).le.trans ?_
        split
        swap; · rw [z]; exact zero_le
        rename_i p
        have n' : update u (.inr (.seed i (.mac gid (number i) (flat x)))) (some mac) (.inr (.seed i (.box mac))) = none := by
          rw [update_of_ne (by simp)]; by_contra c; exact (r.known _ _ c).elim p fun ⟨y, a, b⟩ => g.2.2 y a b
        refine (val_up ..).le.trans ((val_call _ (Sum.inr (Cell.seed i (.box mac))) ..).le.trans ((tabled_none n' _).le.trans ?_))
        rw [← len, ← flat_length, ← xor_law (flat x) _ fun y => F' (out mac y) u', ← avg_const (unif (B (32 * G.width))) (rest _), ← avg_add]
        refine avg_le_avg fun y _ => (val_pure ..).le.trans (e (_, { s with closed := (i, gid, mac) :: s.closed }) _ _ ?_)
        have r' : Zero (few (core { s with closed := (i, gid, mac) :: s.closed })) u u' := r.more rfl rfl
          (fun z => by unfold Shared; split <;> first | exact id | exact fun a y b => a y (.tail _ b))
          fun j y => by cases y <;> first | exact id | exact Or.imp id fun ⟨y, a, b⟩ => ⟨y, .tail _ a, b⟩
        exact (r'.left (i := i) (x := .mac gid (number i) (flat x)) (fun a => a _ (.head _) rfl) (.inr ⟨_, .head _, rfl⟩) (by simp) _).left (i := i) (x := .box mac) (fun a => a _ (.head _) rfl)
          (.inr ⟨_, .head _, rfl⟩) (by simp) _
    _ = _ := by
        rw [val_add, still]; simp only [LawfulMonad.bind_assoc, val_up, val_sample, pure_bind]
        refine congrArg (· + rest s.made) (congrArg (avg (unif Dig)) (funext fun mac => congrArg (avg (unif (B (32 * G.width)))) (funext fun y => ?_)))
        exact (val_pure (tab T) F' (out mac (y.bytes.take (32 * secretLength i))) t').symm
theorem zero_le_one' (c : Win) (B : Caller T) : worth₂ C' ld c 0 (tab T) (tab T) (fun _ => none) B ≤
    worth₂ C' ld c 1 (tab T) (tab T) (fun _ => none) B + ((G.W.qRun ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257 := by
  refine worth_le c (Idle (tab T)) (idle_tabled c 1) ZeroAt (fun s => rest s.made) (fun x => ⟨⟨by simp [few, core, fresh],
    by simp [few, core, fresh], fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, by simp⟩,
    ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.sub_le ..)) _⟩) (fun s z => ?_) (fun s y => zero_base _) (fun s x o _ _ => ?_) B
  · rw [ask_low ld (by omega), ask_low ld (by omega)]; exact zero_base z
  by_cases mk : ∃ m i pid mine, x = .make m i pid mine
  · obtain ⟨m, i, pid, mine, rfl⟩ := mk; exact zero_make s m i pid mine _
  by_cases cl : ∃ i gid seed, x = .close i gid seed
  · obtain ⟨i, gid, seed, rfl⟩ := cl; exact zero_close s i gid seed
  let Rel (c : Core G) (u u' : Tab (Below T)) := c.made = s.made ∧ Zero (few c) u u'
  have b (s' : Box' T) (z) : Cq (tab T) (tab T) (Rel (core s')) (fun _ => Rel (core s')) (base z) (base z) := cq_and fun _ => zero_base z
  have d (s' : Box' T) (m V x) : Even (tab T) (tab T) (Rel (core s')) (drawOf 0 s' m V x) (drawOf 1 s' m V x) :=
    fun D N n t t' F F' r z y k => zero_even s' m V x D _ (fun _ _ a => a) t t' F F' r.2 z (fun _ _ a => y _ _ (n _ _ ⟨r.1, a⟩))
      fun _ _ _ a => k _ _ _ ⟨r.1, a⟩
  have At (s' : Box' T) : Atoms ld 0 1 _ _ (Rel (core s')) s' := atoms_of_draw (by omega) (by omega) (b s') (d s')
  refine stays_of (cp_weak (?_ : Moves C' ld 0 1 _ _ Rel s x) (fun _ _ r => ⟨rfl, r⟩) fun a _ _ r => ⟨r.2, (congrArg rest r.1).le⟩)
  by_cases p : still x
  · exact moves_still At p
  cases x <;> simp only [still, not_true, Op.isOra] at p o
  case own i x =>
    refine moves_own fun g => cq_weak (cq_and (P := s.made = s.made) (A := Zero (few (ownCore (core s) i x))) fun _ =>
      zero_both (z := .inr (.seed i x)) ?_ ?_) (fun _ _ r => ⟨rfl, r.2.more ?_ ?_ ?_ ?_⟩) fun _ _ _ r => ⟨?_, r.2⟩
    · cases x <;> exact g
    · rintro _ _ ⟨⟩; cases x <;> first | trivial | exact .inl (.head _)
    · cases x <;> rfl
    · cases x <;> rfl
    · cases x <;> exact fun _ => id
    · intro j y; cases x <;> cases y <;> first | exact id | exact Or.imp (.tail _) id
    · cases x <;> rfl
  case make => exact (mk ⟨_, _, _, _, rfl⟩).elim
  case draw => exact moves_draw (d s _ _ _ _ _ yes) fun _ _ _ => d s _ _ _ _ _ yes
  case deal m x =>
    refine moves_deal At fun _ _ => ?_
    have d := deal_of_draw (by omega) (by omega) (b s) (d s) m x True _ yes
    split <;> exact ⟨fun _ _ r => r, d⟩
  case ek => exact moves_ek At fun _ _ _ _ r => r
  case dec => exact moves_dec At fun _ _ r => r
  case star => exact moves_star fun _ _ _ _ _ r => r
  case send => exact moves_send At fun ms ek _ _ _ _ _ => cp_weak (B' := fun _ => Rel (core s)) (d s _ _ (.m _ ek) _ _ yes) (fun _ _ r => r) fun _ _ _ r _ => r
  case image V _ => exact moves_image At fun _ => si_of_draw (by omega) (by omega) (b s) (d s) V _ _ yes
  case close => exact (cl ⟨_, _, _, rfl⟩).elim
theorem real_le {a b : ℝ≥0∞} (e : a ≤ b) (f : b ≤ 1) : a.toReal ≤ b.toReal := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top f) e
end Rime.Estimates.Repair.Still.Keygen.Couple
