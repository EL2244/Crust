import Refine.RimeEarned.Statement.Apart
import Refine.RimeEarned.Proof.Once
/-! # The uses of the hash H in a session lie apart -/
noncomputable section
namespace Refine.RimeEarned.Apart
open Classical Rust Fips204 RimeCapped Answered
open Rime (ascii)
variable {φ : Fns} {keep : Bytes → Bytes → Prop} {f : Bytes → Bytes → ℕ → Fin 256}

theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : le n a = le n b) : a = b := by
  have := congrArg number e
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem frames (l l' : List Bytes) (h : Short l) (h' : Short l') (e : framed l = framed l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons y l' => have := congrArg List.length e; simp [framed] at this
  | cons x l ih =>
    cases l' with
    | nil => have := congrArg List.length e; simp [framed] at this
    | cons y l' =>
      simp only [framed, List.flatMap_cons, List.append_assoc] at e
      obtain ⟨a, e⟩ := List.append_inj e (by simp)
      obtain ⟨rfl, e'⟩ := List.append_inj e (le_inj (n := 8) (h x (by simp)) (h' y (by simp)) a)
      rw [ih l' (fun z k => h z (by simp [k])) (fun z k => h' z (by simp [k])) e']
theorem kept {tag l n} (h : keep (label tag) (framed l)) : (φ.only keep f).H tag l n = φ.H tag l n := by
  simp only [Fns.H, Fns.only]; rw [← label, if_pos h]
theorem under (tag l n) : (φ.only (Under tag) f).H tag l n = φ.H tag l n := kept rfl
theorem e_block : (φ.only keep f).toFns.block = φ.toFns.block := by funext a b c d; unfold RimeCapped.Fns.block; rfl
theorem e_shake : (φ.only keep f).shake = φ.shake := rfl
theorem e_pick : Group.pick (φ.only keep f) = Group.pick φ := by
  have b : (φ.only keep f).ball = φ.ball := by funext a b; simp only [Fns.ball, e_shake]
  have s : short (φ.only keep f) = short φ := by funext a c; simp only [short, b]
  have t : fit (φ.only keep f) = fit φ := by funext a c; simp only [fit, s]
  funext a b c d e; simp only [Group.pick, t, e_shake]
theorem e_mask : Signer.mask (φ.only keep f) = Signer.mask φ := by
  have v : Signer.values (φ.only keep f) = Signer.values φ := by funext a b c d; simp only [Signer.values, e_block]
  funext a b c; simp only [Signer.mask, v]
theorem labels : Labels := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro φ f
  · funext a b; simp only [echo, under]
  · funext a; simp only [wait, under]
  · funext a b c; simp only [Group.low, under]
  · funext a b c; simp only [Group.high, under]
  · funext a b c d e; simp only [Group.view, under]
  · funext a b c d e; simp only [Group.view₂, under]
  · funext a b c d e; simp only [Group.view₃, under]
  · funext a b c d e g; simp only [Group.places, under]
  · funext a b c d e g h i j k; simp only [Group.picks, e_pick, under]
  · funext a b c d; simp only [Signer.tag, e_block, under]
  · funext a b c d e g; simp only [Signer.masked, e_mask, under]
theorem stream {tk uses u j r s n} (hu : u ∈ uses) (hr : r < 2 ^ 16) : (φ.only (Drawn tk uses j) f).stream tk u j r s n = φ.stream tk u j r s n :=
  kept ⟨rfl, u, hu, r, hr, s % 256, Nat.mod_lt _ (by norm_num), by rw [cell, show le 1 (s % 256) = le 1 s by simp [le, Fin.ofNat]]⟩
theorem drawn {ρ : Row} {A tk j r x} (h : x ∈ draw φ ρ A tk j r) : ρ.First (φ.stream tk 1 j r 0 (8 * ρ.words)) = some x.y := by
  obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; exact e
theorem found {α β : Type} {l : List α} {g g' : α → Option β} (h : ∀ r ∈ l, g r = g' r) : l.findSome? g = l.findSome? g' := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.findSome?_cons, List.findSome?_cons, h r (by simp), ih fun z k => h z (by simp [k])]
theorem streamed : Streamed := by
  refine ⟨fun tk tk' u u' j j' r r' s s' h a a' b b' c c' d d' e => ?_, fun ρ A tk j => ⟨fun φ f => ?_, fun φ f => ?_, fun φ f r hr x hx => ⟨fun x' hx' => ?_, fun x' hx' e => ?_⟩⟩⟩
  · simp only [Short, List.forall_mem_cons] at h
    have := frames _ _ (by simp [Short]; omega) (by simp [Short]; omega) e
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, e₁, e₂, e₃, e₄⟩ := this
    rw [le_inj (n := 1) a a' e₁, le_inj (n := 2) b b' e₂, le_inj (n := 2) c c' e₃, le_inj (n := 1) d d' e₄]
  · have one r (hr : r < 2 ^ 16) : draw (φ.only (Drawn tk [1, 2] j) f) ρ A tk j r = draw φ ρ A tk j r := by
      simp only [draw, stream (show 1 ∈ [1, 2] by simp) hr, stream (show 2 ∈ [1, 2] by simp) hr]
    unfold nonce
    exact found fun r k => one r ((List.mem_range.1 k).trans (by norm_num))
  · funext x I
    simp only [finer, stream (show 3 ∈ [3] by simp) (show 0 < 2 ^ 16 by norm_num)]
  · have := drawn hx'
    rw [stream (by simp) hr, drawn hx] at this
    exact (Option.some.inj this).symm
  · have a := drawn hx
    have b := drawn hx'
    simp only [Option.mem_def, draw, a, b, e, stream (show 2 ∈ [2] by simp) hr] at hx hx'
    exact Option.some.inj (hx'.symm.trans hx)
theorem every_some {α : Type} [Inhabited α] {n} {g : ℕ → Option α} {y} (h : every n g = some y) {i} (hi : i < n) : g i = some (y i) := by
  unfold every at h
  split_ifs at h with c
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (c i hi)
  rw [← Option.some.inj h, e]; simp only [e, Option.getD_some]
theorem fits {n : Name} {p k b a} (h : n.fits p k b = .ok a) : ∃ x ∈ p.key n.gid, x.a = a := by
  obtain ⟨x, hx, h⟩ := bind_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact ⟨x, must_ok hx, rfl⟩
theorem need_ok {p : Prop} {w u} (h : need p w = .ok u) : p := by
  unfold need at h; split_ifs at h; assumption
theorem stepped : Stepped := by
  refine ⟨fun φ p account fresh b d reply h => ?_, fun φ p account v b f reply h => ?_, fun a set vw Z j x φ f => ?_⟩
  · unfold commit at h ⊢
    split at h
    · cases h
    rename_i x hx
    iterate 2 obtain ⟨_, -, hx⟩ := bind_ok hx
    obtain ⟨x, k, hx⟩ := bind_ok hx
    obtain ⟨_, -, hx⟩ := bind_ok hx
    cases hx
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨⟨_, _⟩, hl, h⟩ := bind_ok h
    obtain ⟨⟨_, _, _⟩, hh, h⟩ := bind_ok h
    cases h
    have k := must_ok k
    have g : x.a.g.gid = part b 1 64 := by simpa using List.find?_some k
    refine ⟨rfl, x, g ▸ k, rfl, fun j hj => every_some (must_ok hy) hj, ⟨rfl, by decide +kernel⟩, ⟨_, must_ok hl⟩, _, must_ok hh⟩
  · obtain ⟨q, h⟩ := of_runs h
    obtain ⟨a, ha, h⟩ := bind_ok h
    iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    obtain ⟨x, hx, rfl⟩ := fits ha
    refine ⟨x, hx, fun j z hz => ?_⟩
    obtain ⟨k, hk, hz⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨y, -, hz⟩ := Option.bind_eq_some_iff.1 hz
    split_ifs at hz with c
    cases hz
    exact ⟨k, hk, rfl, c⟩
  · simp only [Signer.masked, e_mask]
    rw [kept ⟨rfl, rfl⟩]
/-- Functions that tell the input x from all others. -/
def tell (x : Bytes) : Fns :=
  ⟨⟨default, fun _ y _ => if y = x then 1 else 0, fun _ _ _ l _ => l.getD 0 0, default, default, default, default, default, default, default, default⟩, default⟩
theorem told {t t' l l'} (e : ((tell (framed l)).H t l).getD 0 0 = ((tell (framed l)).H t' l').getD 0 0) : framed l = framed l' := by
  by_contra c
  simp [Fns.H, tell, first, List.range_succ_eq_map, Ne.symm c] at e
theorem blocked {φ : Fns} {k u a b n} (hn : 0 < n) (F : ∀ k p c l i, φ.F k p c l i = l.getD 0 0) (e : (φ.block k u 0 a).take n = (φ.block k u 0 b).take n) :
    a.getD 0 0 = b.getD 0 0 := by
  have := congrArg (·[0]?) e
  simpa [RimeCapped.Fns.block, first, F, hn] using this
theorem binding : Binding := by
  refine ⟨frames, fun own gid gid' i i' fresh fresh' made made' date date' names names' s n n' hi hi' hm hm' hd hd' e => ?_, fun key vw vw' i i' l l' s hi hi' hl hl' e => ?_,
    fun g g' r => ⟨fun fd fd' set set' list list' sums sums' s h h' e => ?_, fun k a a' b b' c c' d d' s e => ?_⟩⟩ <;> simp only [Short, List.forall_mem_cons] at s
  · have := frames _ _ (by simp [Short]; omega) (by simp [Short]; omega) (told (blocked (by norm_num) (fun _ _ _ _ _ => rfl) (e (tell _))))
    simp only [List.cons.injEq, List.append_assoc, and_true] at this
    obtain ⟨rfl, a, rfl, b⟩ := this
    obtain ⟨b₁, c⟩ := List.append_inj b (by simp)
    obtain ⟨c₁, rfl⟩ := List.append_inj c (by simp)
    rw [le_inj (n := 2) hi hi' a, le_inj (n := 8) hm hm' b₁, le_inj (n := 8) hd hd' c₁]
  · have := frames _ _ (by simp [Short]; omega) (by simp [Short]; omega) (told (blocked (by norm_num) (fun _ _ _ _ _ => rfl) (e (tell _))))
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, a, b⟩ := this
    rw [le_inj (n := 2) hi hi' a, le_inj (n := 2) hl hl' b]
  · simp only [Group.view, ← r] at e
    have := frames _ _ (by split_ifs <;> simp [Short] <;> omega) (by split_ifs <;> simp [Short] <;> omega) (told (congrArg (·.getD 0 0) (e (tell _))))
    split_ifs at this with k <;> simp only [List.cons.injEq, and_true] at this
    · obtain ⟨a, rfl, rfl, rfl⟩ := this; exact ⟨by rw [a], fun c => absurd k c⟩
    · obtain ⟨a, rfl, b, rfl, rfl⟩ := this; exact ⟨by rw [a], fun _ => le_inj (n := 8) h h' b⟩
  · simp only [Group.view₂, Group.view₃, ← r, if_neg k] at e
    have := frames [a, b, c, d] [a', b', c', d'] (by simp [Short]; omega) (by simp [Short]; omega)
      (e.elim (fun e => told (congrArg (·.getD 0 0) (e (tell _)))) fun e => told (congrArg (·.getD 0 0) (e (tell _))))
    simpa using this
theorem tail (b : Bytes) (m n) : part b m n ++ b.drop (m + n) <:+ b := by
  rw [part, ← List.drop_drop, List.take_append_drop]
  exact List.drop_suffix _ _
theorem consents : Consents := fun φ p account r gid ctx msg b v reply h => by
  obtain ⟨q, h⟩ := of_runs h
  obtain ⟨a, ha, h⟩ := bind_ok h
  iterate 4 obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, k, h⟩ := bind_ok h
  cases h
  obtain ⟨rfl, rfl, rfl⟩ := need_ok k
  obtain ⟨x, hx, rfl⟩ := fits ha
  refine ⟨rfl, ?_, x, hx, rfl, _, _, rfl⟩
  exact tail ..
end Refine.RimeEarned.Apart
