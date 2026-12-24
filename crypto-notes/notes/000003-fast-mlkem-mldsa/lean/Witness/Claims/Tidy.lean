import Proof.Left.Final
import Witness.Claims.Left
/-! # `Leaves` accepts the correct twins of the functions of `Left.lean` -/
namespace PQ.Leaving
open NistP.Edge PQ.Left

def straight : Code → Bool
  | .ite .. => false
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => straight a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .scope _ a _ b | .seq a b | .loop a b | .call a b | .arg a b => straight a && straight b
  | .copy _ a b c | .fill a b c => straight a && straight b && straight c
  | .apart a b c d => straight a && straight b && straight c && straight d
  | _ => true

/-- The functions without branches. -/
def unbranched : Program := { text with funcs := text.funcs.filter (straight ·.2.body) }
def nothing : Outside := fun _ _ _ => none
def silent : Leak := fun _ _ _ => []

theorem straight_arguments : ∀ {c}, straight c = true → (arguments c).all straight = true := fun {c} h => by
  induction c <;> simp_all [arguments, straight]

theorem turnless {t v m e w n l r} (h : Run unbranched nothing silent t v m e w n l r) :
    (match t with | .code c => straight c = true | .list a => a.all straight = true | .call .. => True) → turns l = [] := by
  have ops {c a} (k : straight c = true) (o : operands c = some a) : a.all straight = true := by cases c <;> cases o <;> simp_all [straight]
  induction h with
  | op o _ q a => exact fun k => by rw [turns_append, (did q).1, a (ops k o)]; rfl
  | opJump o _ a => exact fun k => a (ops k o)
  | jump c _ a => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp_all [straight]
  | scope _ _ _ a b => intro k; simp only [straight, Bool.and_eq_true] at k; rw [turns_append, b k.2]; exact a k.1
  | call _ _ _ _ _ a b c => intro k; simp only [straight, Bool.and_eq_true] at k; simp [turns_append, a k.1, b (straight_arguments k.2), c trivial]
  | callJump _ _ a b => intro k; simp only [straight, Bool.and_eq_true] at k; simp [turns_append, a k.1, b (straight_arguments k.2)]
  | outside _ x => cases x
  | inside f _ _ _ _ a =>
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 f
    exact fun _ => by rw [turns_append, a (List.mem_filter.1 (e ▸ List.mem_append_right _ (List.mem_cons_self ..) : _ ∈ unbranched.funcs)).2]; rfl
  | _ => simp_all [straight, turns_append] <;> rfl

def env : Env := ⟨0, fun _ _ => none, [], [], 4, 4⟩

theorem accepted {f o} (h : check env (unbranched.funcs.reverse.map fun e => (key e.1, e.2)) f (start o copying.sig.params 0) = true) :
    Leaves unbranched nothing silent f copying o := fun args m _ _ _ _ _ _ _ _ _ _ _ ad ad' first sz _ before after run run' => by
  have b : Begins o args copying.sig.params _ := begins (like_refl _) rfl fun | 0, _, e, _ | 1, _, e, _ | _ + 2, _, e, _ => nomatch e
  let Z : Scene := ⟨env, unbranched, nothing, silent, fun _ _ => False, ctxOf b ad.1 ad.2.1, Nat.zero_le _, ⟨nofun, nofun, nofun⟩, nofun, nofun, fun _ _ _ => rfl⟩
  obtain ⟨outs, c⟩ := Option.isSome_iff_exists.1 h
  have vals := start_vals (b := b) (ld := ad.1) (fit := ad.2.1) first
  obtain ⟨-, x, -, -, -, st⟩ := sound (Z := Z) run (Found.of (P := unbranched) (by decide +kernel)) (.call c vals vals) run'
    ⟨start_holds (b := b) (ld := ad.1) (fit := ad.2.1) ad.1 rfl ad.2.1 first, start_holds (b := b) (ld := ad.1) (fit := ad.2.1) ad'.1 sz ad'.2.1 first,
      ⟨rfl, nofun⟩, ⟨rfl, nofun⟩⟩ ⟨[], [], by rw [turnless run trivial, turnless run' trivial]⟩
  rcases st.mem.eq (start_equal (b := b) (ld := ad.1) (fit := ad.2.1) ad'.1 before) ⟨nofun, fun _ _ _ _ => rfl⟩ with ⟨j, y, i, e1, real, z, ne⟩ | z
  · obtain ⟨c, hc, rfl, w⟩ := st.mem.one.after j y i e1 (.inr z)
    obtain ⟨_, _, _, _, _, _, p, _, e1, pos, e2, -⟩ := real_ptr (b := b) (ld := ad.1) (fit := ad.2.1) real
    exact absurd (e2 ▸ after c hc _ _ _ _ _ _ p e1 pos i w.1 w.2) ne
  · exact z.2.2.2

/-- What is cleared, small or open may be left. -/
theorem twins : ∀ e ∈ ([("wipes", {}), ("calls_wipes", {}), ("eight", {}), ("keeps", { before := [{ j := 1 }] }), ("keeps", { after := [{ j := 0 }] }),
    ("keeps_middle", { before := [{ j := 1, lo := 4, hi := some 12 }] }), ("keeps_middle", { after := [{ j := 0, lo := 4, hi := some 12 }] }),
    ("keeps_old", { before := [{ j := 0 }] })] : List (String × Open)), Leaves unbranched nothing silent e.1 copying e.2 := fun e he =>
  accepted (by revert e; decide +kernel)

/-- These calls run. -/
theorem twins_run : ∀ f ∈ ["wipes", "calls_wipes", "eight", "keeps", "keeps_middle", "keeps_old"],
    (go unbranched nothing silent 60 (.call f (given 0 3 5).args) #[] (given 0 3 5).mem).isSome = true := by decide +kernel

end PQ.Leaving
