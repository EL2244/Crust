import Proof.Dsa.C.Message
import Proof.Dsa.C.Outside
import NistP.Edge.QuietPlan
/-! # message_state satisfies its contract, in constant time -/
namespace PQ.Dsa.C
open NistP.Edge Spec.Keccak
variable [Perm]

omit [Perm] in
theorem word_of {n : Nat} {b : Bytes} (h : n < 2 ^ 64) (e : (encode 8 (.int n)).getD [] = cells b) : little b = n ∧ b[0]! = (UInt8.ofNat n).toBitVec := by
  rw [encode_int, Option.getD_some, cells_eq] at e
  have : b = cooked (le 8 n) := by rw [bytes_inj e, cooked_raw]
  exact ⟨this ▸ little_word h, by rw [this, le_succ]; rfl⟩

theorem message_with {P Q X X' Λ ρ γ T s} {R : Nat → List Val → List Bytes → List Event → Prop} (hQ : Program.Has Q msg ρ γ)
    (hk : Absorbing Q X' (ρ "fastpq_keccak_one136")) {g : Sig} (like : Like (messageState T s).sig g)
    (lift : ∀ m args z v m' l, P.Loaded m → (∀ a ∈ args, a.before m.size) → Runs Q X' (ρ "message_state") args m v m' l →
      ∃ l', Ev P X Λ (.call (ρ "message_state") args) #[] m (.ok [v]) #[] m' l' ∧ R m.size args z l') :
    ServesWith P X Λ (ρ "message_state") { messageState T s with sig := g } R := by
  obtain ⟨_, ps, _, st, _⟩ := g
  obtain ⟨rfl, len, like⟩ : st = false ∧ _ := like
  match ps, len with
  | [_, _, _, _, _, _, _], _ =>
  simp only [messageState, sig, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons] at like
  obtain ⟨rfl, rfl, rfl, ⟨n1, rfl⟩, rfl, ⟨n2, rfl⟩, rfl, -⟩ := like
  rintro m args ins hl ⟨len, l, e, ok, ap⟩ - cs hp
  match args, len with
  | [a0, a1, a2, a3, a4, a5, a6], _ =>
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, e0, _, ⟨_, e1, _, ⟨_, e2, _, ⟨_, e3, _, ⟨_, e4, _, ⟨_, e5, _, ⟨_, e6, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := e
  rcases a0 with _ | p | _ | _ <;> simp only [Param.output, Param.areas, reduceCtorEq, Option.some.injEq] at e0
  rcases a1 with _ | r | _ | _ <;> simp only [Param.input, Param.areas, reduceCtorEq, Option.some.injEq] at e1
  rcases a2 with dom | _ | _ | _ <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e2
  rcases a3 with _ | q | _ | _ <;> simp only [Param.input, Param.areas, reduceCtorEq, Option.some.injEq] at e3
  rcases a4 with cl | _ | _ | _ <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e4
  rcases a5 with _ | t | _ | _ <;> simp only [Param.input, Param.areas, reduceCtorEq, Option.some.injEq] at e5
  rcases a6 with tl | _ | _ | _ <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e6
  obtain ⟨b2, rfl⟩ := e2; obtain ⟨b4, rfl⟩ := e4; obtain ⟨b6, rfl⟩ := e6
  subst e0 e1 e3 e5
  simp [widen] at ok ap
  obtain ⟨⟨-, room⟩, o1, o3, o5⟩ := ok
  have li : ins.length = 6 := by simpa [Sig.inCells, Param.output, Param.input] using (congrArg List.length cs).symm
  match ins, li with
  | [tr, d, cx, c, tx, k], _ =>
  simp only [Sig.inCells, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, Param.output, Param.input, List.map_nil,
    List.map_cons, List.nil_append, List.cons_append, spanCells, plus, Nat.add_zero, Nat.sub_zero, List.cons.injEq, cells_eq] at cs
  simp only [← cells_eq d, ← cells_eq c, ← cells_eq k] at cs
  obtain ⟨c0, c1, c2, c3, c4, c5, -⟩ := cs
  have len {p : Ptr} {n : Nat} {b : Bytes} (e : m.read p n = bytes (raw b)) : n = (raw b).length := by simpa [bytes] using congrArg List.length e
  obtain ⟨p1, p2, p3, p4⟩ : little d < 256 ∧ little c = cx.length ∧ cx.length < 256 ∧ little k = tx.length := hp
  obtain ⟨w1, v1⟩ := word_of b2 c1
  obtain ⟨w3, v3⟩ := word_of b4 c3
  obtain ⟨w5, -⟩ := word_of b6 c5
  obtain rfl : cl = (raw cx).length := by simp; omega
  obtain rfl : tl = (raw tx).length := by simp; omega
  obtain ⟨_, _, run, o, lo, rfl, rfl, po⟩ := message_call hQ hk (dom := dom) (len c0).symm (by omega) (by simpa using p3) b6 room
    (Ly.holds_intro o1 c0 (len c0)) (Ly.holds_intro o3 c2 (len c2)) (Ly.holds_intro o5 c4 (len c4)) (len c4 ▸ ap.2.2)
  obtain ⟨seen, run⟩ := run.runs
  have f := Ly.ok_facts (Ly.room_ok room)
  obtain ⟨l', ev, hR⟩ := lift _ _ _ _ _ _ hl (by
    simp [Val.before, f.1, (Ly.ok_facts o1).1, (Ly.ok_facts o3).1, (Ly.ok_facts o5).1]) run
  have fr := frame m p o
  refine ⟨_, _, l', ev, hR, .inl ⟨[cooked o], ?_, ?_, rfl⟩, fr.1, fr.2.1, fun b x => (fr.2.2 b x).imp_right fun h => ⟨?_, h.2⟩⟩
  · refine po.trans (congrArg (fun x => absorb 136 (pad 136 0x1f x)) ?_)
    simp only [message, List.getElem!_cons_zero, List.getElem!_cons_succ, v1, v3]
    simp [cooked, raw, Function.comp_def]
  · simp only [Sig.outCells, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, Param.output, Param.input, List.map_nil,
      List.map_cons, List.nil_append, List.append_nil, spanCells, plus, Nat.add_zero, Nat.sub_zero, cells_eq, raw_cooked, Bool.false_eq_true, ite_false]
    rw [Ly.read_within (by simp [bytes, lo]) (by simp [bytes, lo]; omega), Nat.sub_self, slice_all rfl (by simp [bytes, lo])]
  · exact ⟨_, _, _, _, _, _, p, (0, 200), List.mem_cons_self .., by simp, h.1.1, h.1.2.1, by simpa [lo] using h.1.2.2⟩

def naming (f : String) (g : String) : String := if g = "fastpq_keccak_one136" then f else g

/-- The functions, with the Keccak routine renamed to f. -/
def msgFor (f : String) : Program := ⟨msg.funcs.map fun x => (x.1, ⟨x.2.params, x.2.vars, x.2.body.rename (naming f) id⟩), []⟩

omit [Perm] in
theorem msgFor_has (f : String) : (msgFor f).Has msg (naming f) id :=
  ⟨fun g F h => by
    have := mem_of_lookup h
    simp only [msg, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, nofun⟩

omit [Perm] in
theorem message_only {ι : Type} {π : ι → Perm} {X : ι → Outside} {P f a64 s' T s} (hP : Program.Extends P (msgFor f)) (hf : P.funcs.lookup f = none)
    (quiet : ∀ {X}, Tame X [f] [] → ∀ e ∈ [("message_state", ([] : List Nat))], Quiet (msgFor f) X e.1 e.2 [f])
    (ho : ∀ w n, 1 ≤ n → n ≤ 12 → Obeys (X w) f (@one (π w) a64 s' n)) (g : Sig) (like : Like (@messageState real T s).sig g) :
    Steadily P (fun w => only (X w) f a64 s') (fun _ g a _ => touches a64 s' g a) "message_state" fun w => { @messageState (π w) T s with sig := g } := by
  obtain ⟨shown, h⟩ := quiet (tame (π := π) (a64 := a64) (s := s') ho) _ (List.mem_cons_self ..)
  have none : (msgFor f).funcs.lookup f = none := by
    cases e : (msgFor f).funcs.lookup f with
    | none => rfl
    | some F => rw [hP.1 _ _ e] at hf; cases hf
  exact ⟨fun n a _ => spell (msgFor f) (touches a64 s') (shown n (publicArgs [] a)), fun w => letI := π w
    message_with (msgFor_has f) (absorbing none (ho w)) like fun m a _ v m' l _ hb run =>
      ⟨_, (Ev.of_runs run).spelled hP.1 (fun _ _ _ _ e => ⟨by rw [(proper (X := X w) (f := f) (a64 := a64) (s := s') e).1]; exact hf, e, rfl⟩), by rw [(h _ ⟨w, rfl⟩ a m v m' l nofun hb run).1]⟩⟩

end PQ.Dsa.C
