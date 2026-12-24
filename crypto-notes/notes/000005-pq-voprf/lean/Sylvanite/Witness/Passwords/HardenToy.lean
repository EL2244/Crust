import Sylvanite.Witness.Passwords.Harden
import Sylvanite.Witness.Passwords.RecoverToy
/-! A toy scheme meets the hypotheses of the witnesses, and with a hash function that tells keys apart it meets `Tells`. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Recover

def reqOf (shw : Bool) (x : Bytes) : Bytes := Recover.norm num(digestBytes) (if shw then x else [])

/-- The request shows the input if `shw`, the server answers one zero byte, and the output is `fin` of the response. -/
noncomputable def toy (shw : Bool) (fin : Bytes → Option Bytes) : Scheme Bytes H Unit :=
  { clear with
    blindEval := fun _ _ _ => pure ((), some [0])
    blind := fun _ _ xs => pure ((), some (reqOf shw (xs.headD []), ()))
    finalize := fun _ r => pure (((), (fin r).map ([·])), ()) }

variable (shw : Bool) (fin : Bytes → Option Bytes) (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes)

def toyW : Works Unit Unit Unit where
  H s := f (domain ++ s)
  hard := hard
  shape := ⟨true, 0, num(digestBytes), 1⟩
  Pair _ _ := True
  Sess _ _ _ x req := req = reqOf shw x
  Resp _ _ _ r := r = [0]
  F _ _ _ := [0]

/-- The answers of the toy scheme. -/
def Toy : ∀ q : Call Unit Unit Unit, q.Ans → Prop
  | .block s, r => r = f (domain ++ s)
  | .rand n, r => r.length = n
  | .hard c a y, r => r = hard c a y
  | .oprf .gen, r => r = some ((), [], [])
  | .oprf (.corrupt _), _ => True
  | .oprf (.evaluate ..), r => r = some [0]
  | .oprf (.validate ..), r => r = some ()
  | .oprf (.blind _ _ x), r => r = some (reqOf shw x, ())
  | .oprf (.finalize _ y), r => r = fin y

theorem toy_obeys : Obeys (toy shw fin) hard f (Toy shw fin f hard) := by
  rintro (s | n | _ | (_ | _ | _ | _ | _ | ⟨_, y⟩)) l o ho
  case rand =>
    obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 ho
    cases (PMF.mem_support_pure_iff ..).1 e
    exact mem_bytes.1 hb
  case gen =>
    obtain ⟨b, -, e⟩ := (PMF.mem_support_bind_iff ..).1 ho
    cases (PMF.mem_support_pure_iff ..).1 e
    rfl
  case finalize =>
    cases (PMF.mem_support_pure_iff ..).1 ho
    change ((fin y).map ([·])).bind List.head? = fin y
    cases fin y <;> rfl
  all_goals cases (PMF.mem_support_pure_iff ..).1 ho; first | rfl | trivial

theorem length_req (x) : (reqOf shw x).length = num(digestBytes) := by simp [reqOf, Recover.norm]

theorem toy_live (q r) (h : Toy shw fin f hard q r) :
    Live' (toyW shw f hard) [] (fun _ _ => True) (fin [0] = some [0]) q r := by
  rcases q with s | n | _ | (_ | _ | _ | _ | _ | ⟨_, y⟩) <;> try exact h
  · exact ⟨(), [], h, trivial⟩
  · exact fun _ => ⟨[0], h, rfl, rfl⟩
  · exact fun _ _ _ => ⟨(), h, trivial⟩
  · exact ⟨_, (), h, rfl, Nat.zero_le _, (length_req ..).le, by rw [length_req]; decide⟩
  · rintro e _ _ _ _ _ - - rfl; exact h.trans e

theorem toy_fine : Fine (toy shw some) hard f (toyW shw f hard) [] fun _ _ => True :=
  ⟨fun q l o ho => by
    have := toy_live shw some f hard q _ (toy_obeys shw some f hard q l o ho)
    rw [eq_self] at this
    exact this,
    by decide, rfl⟩

/-! ### A hash function that tells keys apart -/

/-- The tag of an envelope is its key, rw is field `i`, and the input is the password. -/
structure Echo (i : ℕ) (g : Bytes → Block) : Prop where
  tag : ∀ k fs, hashF g num(digestBytes) "envelope tag" (k :: fs) = Recover.norm num(digestBytes) k
  rw : ∀ fs, hashF g num(digestBytes) "rw" fs = Recover.norm num(digestBytes) (fs.getD i [])
  input : ∀ w, hashF g num(digestBytes) "input" [w] = Recover.norm num(digestBytes) w

theorem length_norm (n x) : (Recover.norm n x).length = n := by simp [Recover.norm]

theorem exists_echo (i : ℕ) : ∃ f : Bytes → Block, Echo i fun s => f (domain ++ s) := by
  classical
  have : ∀ x : Bytes, ∃ b, first num(digestBytes) b = Recover.norm num(digestBytes) x := fun x => by
    have := mem_bytes.2 (length_norm num(digestBytes) x)
    rw [← map_first (by decide), PMF.mem_support_map_iff] at this
    exact this.imp fun _ => And.right
  choose blk hb using this
  let pick (s : Bytes) : Bytes :=
    if h : ∃ fs, s = frame "rw" fs then h.choose.getD i [] else
    if h : ∃ fs, s = frame "input" fs then h.choose.headD [] else
    if h : ∃ fs, s = frame "envelope tag" fs then h.choose.headD [] else []
  have ch : ∀ l fs (h : ∃ fs', frame l fs = frame l fs'), h.choose = fs := fun l fs h => (frame_same.1 h.choose_spec).symm
  refine ⟨fun s => blk (pick (s.drop domain.length)), fun k fs => ?_, fun fs => ?_, fun w => ?_⟩ <;>
    simp only [hashF, List.drop_left, hb, pick]
  · rw [dif_neg fun ⟨_, e⟩ => frame_ne (by decide) _ _ e, dif_neg fun ⟨_, e⟩ => frame_ne (by decide) _ _ e,
      dif_pos ⟨_, rfl⟩, ch]; rfl
  · rw [dif_pos ⟨_, rfl⟩, ch]
  · rw [dif_neg fun ⟨_, e⟩ => frame_ne (by decide) _ _ e, dif_pos ⟨_, rfl⟩, ch]; rfl

theorem Echo.closed {i g} (h : Echo i g) {k k' : Bytes} (ne : Recover.norm num(digestBytes) k ≠ Recover.norm num(digestBytes) k') (c c' s n) :
    discloseF g k c (encloseF g k' c' s n) = .error .denied := by
  refine if_neg fun ⟨l, e⟩ => ne ?_
  rw [length_encloseF] at l
  rwa [h.tag, encloseF, List.drop_left' (by simp; omega), h.tag] at e

/-- `Tells` can be met. -/
theorem exists_tells {w₀ w₁ : Bytes} (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) (ne : w₀ ≠ w₁) :
    ∃ f, Tells (toyW shw f hard) [] w₀ w₁ := by
  obtain ⟨f, h⟩ := exists_echo 4
  refine ⟨f, fun _ _ _ _ _ _ e => ?_⟩
  erw [h.closed] at e
  · cases e
  · simpa [rwOf, rwF, toyW, h.rw, h.input, norm_eq l₀, norm_eq l₁] using ne

end Sylvanite.Pw.Harden
