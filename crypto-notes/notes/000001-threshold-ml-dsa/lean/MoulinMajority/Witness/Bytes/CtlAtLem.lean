import MoulinMajority.Witness.Bytes.CtlAtParse
import MoulinMajority.Witness.Bytes.CtlAtTale
open MoulinMajority.ByteBlame MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Moulin.Proof.Box (Ora)
open MoulinMajority.ByteMove.Run (Tri kit)

section more
variable {G : Setup} {σ τ : Type}
theorem ca_smap (f : σ → τ) (P : ByteBlame.Coordinator G σ) (m : ByteBlame.CoordRuns G) : (f <$> P) m = (fun r => (f r.1, r.2)) <$> P m := rfl
theorem ca_smove (x : ByteMove G) (m : ByteBlame.CoordRuns G) : ByteBlame.move x m = .ask (.inl x) fun y => .ret (y, m) := rfl
theorem ca_spure (b : σ) (m : ByteBlame.CoordRuns G) : (pure b : ByteBlame.Coordinator G σ) m = .ret (b, m) := rfl
end more

theorem ca_r_ora (h : Calls Tri) (z : Ora) : caResp h (.inr (.ora z)) = caOra z := rfl
theorem ca_r_fn (h : Calls Tri) (f : Fun) : caResp h (.inr (.fn f)) = caFun f := rfl
theorem ca_r_start (h : Calls Tri) (j : Party Tri) (d : Bytes) : caResp h (.inr (.start j d)) = some (caFirst j) := rfl
theorem ca_r_reply (h : Calls Tri) (c : ℕ) (a b : Bytes) : caResp h (.inr (.reply c a b)) = caReply h c := rfl
theorem ca_r_word (h : Calls Tri) (w : OperatorCall Tri) : caResp h (.inl w) = some () := rfl
theorem ca_r_stop (h : Calls Tri) (c : ℕ) : caResp h (.inr (.abort c)) = some [] := rfl
theorem ca_member {G : Setup} (S : Finset (Party G)) (key : KeyInfo) (K : ℕ) (i : Party G) :
    ∃ K0, (Task.plan (.batch S key K)).party (.batch S key K) i = .send {} K0 ∧ ∀ r l, ∃ s K', K0 r l = .send s K' :=
  ⟨_, rfl, fun _ _ => ⟨_, _, rfl⟩⟩

section more2
variable {G : Setup}
theorem ca_scount (m : ByteBlame.CoordRuns G) : count m = .ask (.inr none) fun y => .ret (y, m) := rfl
theorem ca_shear (v : ByteBlame.View G) (m : ByteBlame.CoordRuns G) : ByteBlame.askCorrupt v m = .ask (.inr (some (m, v))) fun y => .ret (y, m) := rfl
theorem ca_smodify (f : ByteBlame.CoordRuns G → ByteBlame.CoordRuns G) (m : ByteBlame.CoordRuns G) : (modify f : ByteBlame.Coordinator G PUnit) m = .ret (PUnit.unit, f m) := rfl
end more2
theorem ca_in (key : KeyInfo) (K : Size) (j : Party Tri) : j ∈ (Task.batch [caS0, caS1, caS2].toFinset key K).parties \ Tri.corrupt := by
  simp only [Task.parties, mem_sdiff, List.mem_toFinset]
  refine ⟨?_, Finset.notMem_empty j⟩
  have := j.2
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · simp only [Tri, trio] at hj; omega

theorem ca_in3 (key : KeyInfo) (K : Size) (j : Fin 3) : j ∈ (Task.batch [caS0, caS1, caS2].toFinset key K).parties \ Tri.corrupt := ca_in key K j

section upd
variable {G : Setup} (k : Kit G) (rule : Bool)
theorem ca_upd_hash (s : Log G) (x : Bytes) (y : (Fun.hash x).Ans) : caUpd k rule s (.fn (.hash x)) y = s := by
  have hr : decide (Rare (G := G) (.fn (.hash x)) y) = false := decide_eq_false id
  rcases s with ⟨a, b, c, d⟩
  cases rule <;> simp [caUpd, Log.after, Holds, hr]
theorem ca_upd_ora_a (s : Log G) (r : Shared.Gauss.Key) (y : (Ora.a r).Ans) : caUpd k rule s (.ora (.a r)) y = s := by
  have hr : decide (Rare (G := G) (.ora (.a r)) y) = false := decide_eq_false id
  rcases s with ⟨a, b, c, d⟩
  cases rule <;> simp [caUpd, Log.after, Holds, hr]
theorem ca_upd_start (s : Log G) (j : Party G) (d b : Bytes) :
    caUpd k rule s (.start j d) (some b) = { s with parties := s.parties ++ [j] } := by
  have hr : decide (Rare (G := G) (.start j d) (some b)) = false := decide_eq_false id
  rcases s with ⟨a, b, c, d⟩
  cases rule <;> simp [caUpd, Log.after, Holds, hr]
end upd

def caTrip {β : Type} (a b c : β) : Party Tri → β := fun j => if j.val = 0 then a else if j.val = 1 then b else c
theorem ca_each {β : Type} (f : Party Tri → ByteBlame.Coordinator Tri β) :
    each Tri.n f = f caS0 >>= fun a => f caS1 >>= fun b => f caS2 >>= fun c => pure (caTrip a b c) := by
  show each 3 f = _
  simp only [each, LawfulMonad.bind_assoc, pure_bind]
  congr 1; funext a; congr 1; funext b; congr 1; funext c; congr 1
  funext j
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · rfl
  · rfl
  · rfl
  · exact absurd hj (by omega)

section meets
variable {G : Setup} (k : Kit G) (rule refuse : Bool) {α β : Type}
theorem ca_up_q (q : Question G) (f : ByteBlame.CorruptReply G → CoordinatorProg G β) (F : CoordinatorProg G β → Log G → Prog (Call G) Reply α)
    (s : Log G) : upToC k rule F (.ask (.inr (some q)) f) s = F (.ask (.inr (some q)) f) s := rfl
theorem ca_up_ret (b : β) (F : CoordinatorProg G β → Log G → Prog (Call G) Reply α) (s : Log G) :
    upToC k rule F (.ret b) s = F (.ret b) s := rfl
theorem ca_meet_word (w : OperatorCall G) (g : Reply (.inl w) → Prog (Play G) Play.Reply α) (H : CoordinatorProg G (β × List ℕ))
    (s : Log G) : meetC k rule refuse (.ask (.inl (.inl w)) g) H s =
      .ask (.inl w) fun y => meetC k rule refuse (g y) H (s.after k (.inl w) y) := rfl
theorem ca_meet_act (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (Play G) Play.Reply α) (q : Question G)
    (f : ByteBlame.CorruptReply G → CoordinatorProg G (β × List ℕ)) (s : Log G) :
    meetC k rule refuse (.ask (.inr a) g) (.ask (.inr (some q)) f) s =
      upToC k rule (fun h s => meetC k rule refuse (g (asked h)) h s) (f { a with mute := a.mute ∪ s.cut }) { s with cut := ∅ } := rfl
theorem ca_meet_ret (a : α) (y : β × List ℕ) (s : Log G) :
    meetC k rule refuse (.ret a) (.ret y : CoordinatorProg G (β × List ℕ)) s = .ret (a, some y.1, s.odd) := rfl
theorem ca_asked (q : Question G) (f : ByteBlame.CorruptReply G → CoordinatorProg G β) : asked (.ask (.inr (some q)) f : CoordinatorProg G β) = some q := rfl
theorem ca_asked_ret (b : β) : asked (.ret b : CoordinatorProg G β) = none := rfl
theorem ca_ans_ret {R : Responder G} {γ : Type} (b : γ) (h : Calls G) (a : γ) : Answered R (.ret b) h a ↔ a = b := Iff.rfl
end meets

section steps
variable {G : Setup} (k : Kit G) (rule refuse : Bool) {α β : Type} {R : Responder G}
theorem ca_q_step {F : CoordinatorProg G β → Log G → Prog (Call G) Reply α} {q : Question G} {f : ByteBlame.CorruptReply G → CoordinatorProg G β}
    {s : Log G} {h : Calls G} {a : α} (c : Answered R (F (.ask (.inr (some q)) f) s) h a) :
    Answered R (upToC k rule F (.ask (.inr (some q)) f) s) h a := c
theorem ca_word_step {w : OperatorCall G} {g : Reply (.inl w) → Prog (Play G) Play.Reply α} {H : CoordinatorProg G (β × List ℕ)}
    {s : Log G} {h : Calls G} {a : α × Option β × Bool}
    (c : Answered R (meetC k rule refuse (g (R h (.inl w))) H (s.after k (.inl w) (R h (.inl w)))) (h ++ [⟨.inl w, R h (.inl w)⟩]) a) :
    Answered R (meetC k rule refuse (.ask (.inl (.inl w)) g) H s) h a := c
theorem ca_act_step {a' : ByteBlame.CorruptReply G} {g : Option (Question G) → Prog (Play G) Play.Reply α} {q : Question G}
    {f : ByteBlame.CorruptReply G → CoordinatorProg G (β × List ℕ)} {s : Log G} {h : Calls G} {a : α × Option β × Bool}
    (c : Answered R (upToC k rule (fun h s => meetC k rule refuse (g (asked h)) h s) (f { a' with mute := a'.mute ∪ s.cut })
      { s with cut := ∅ }) h a) :
    Answered R (meetC k rule refuse (.ask (.inr a') g) (.ask (.inr (some q)) f) s) h a := c
end steps

theorem ca_first_not (key : KeyInfo) (p : List Bytes) :
    ¬ (ByteBlame.sortMessages (paL key p)
      (fun j => some (caFirst j)) fun j d => (ByteBlame.parts (paL key p) j d).isSome = true).Nonempty := pa_first key p
theorem ca_trip_fst {β γ : Type} (a b c : β) (x y z : γ) (j : Party Tri) : (caTrip (a, x) (b, y) (c, z) j).1 = caTrip a b c j := by
  unfold caTrip; split_ifs <;> rfl
theorem ca_trip_first : caTrip (some (caFirst caS0)) (some (caFirst caS1)) (some (caFirst caS2)) = fun j => some (caFirst j) := by
  funext j
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · rfl
  · rfl
  · rfl
  · exact absurd hj (by simp only [Tri, trio]; omega)
section afters
variable {G : Setup} (k : Kit G) (s : Log G)
theorem ca_after_fn (f : Fun) (y : f.Ans) : s.after k (.inr (.fn f)) y = s := rfl
theorem ca_after_ora (z : Ora) (y : z.Ans) : s.after k (.inr (.ora z)) y = s := rfl
theorem ca_after_start (j : Party G) (d b : Bytes) : s.after k (.inr (.start j d)) (some b) = { s with parties := s.parties ++ [j] } := rfl
theorem ca_after_reply (c : ℕ) (a b : Bytes) (y : Option Bytes) : s.after k (.inr (.reply c a b)) y = s := rfl
theorem ca_after_stop (c : ℕ) (y : Option Bytes) : s.after k (.inr (.abort c)) y = s := rfl
theorem ca_after_restart (h : Party G) (y : Option Unit) : s.after k (.inl (.restart h)) y =
    { s with dead := s.dead ++ (List.range s.parties.length).filter (fun c => ∃ j ∈ s.parties[c]?, k.host j = h) } := rfl
end afters

theorem ca_act_mute (M : Finset (Party Tri)) : (caAct M).mute = M := rfl
theorem ca_C : Tri.corrupt = ∅ := rfl

theorem ca_first_not' (key : KeyInfo) (p : List Bytes) (said : Party Tri → Bytes) (c0 c1 c2 : ℕ) :
    ¬ (ByteBlame.sortMessages (paL key p) (fun j => if j ∈ (∅ : Finset (Party Tri)) ∪ ∅ then none else if j ∈ (∅ : Finset (Party Tri)) then some (said j)
      else (caTrip (some (caFirst caS0), c0) (some (caFirst caS1), c1) (some (caFirst caS2), c2) j).1)
      fun j d => (ByteBlame.parts (paL key p) j d).isSome = true).Nonempty := by
  have hw : (fun j : Party Tri => if j ∈ (∅ : Finset (Party Tri)) ∪ ∅ then none else if j ∈ (∅ : Finset (Party Tri)) then some (said j)
      else (caTrip (some (caFirst caS0), c0) (some (caFirst caS1), c1) (some (caFirst caS2), c2) j).1) = fun j => some (caFirst j) := by
    funext j
    simp only [Finset.empty_union, Finset.notMem_empty, if_false, ca_trip_fst]
    exact congrFun ca_trip_first j
  rw [hw]
  exact pa_first key p

theorem ca_ite_p {G : Setup} (k : Kit G) (rule : Bool) {α β γ δ : Type} {R : Responder G} {c : Prop} [Decidable c]
    {A B : ByteBlame.Coordinator G δ} {m : ByteBlame.CoordRuns G}
    {g : δ × ByteBlame.CoordRuns G → Prog (ByteMove G ⊕ Option (Question G)) (Two ByteMove.Reply (Asks G)) γ}
    {F : CoordinatorProg G β → Log G → Prog (Call G) Reply α} {M : γ → β} {s : Log G} {h : Calls G} {a : α}
    (hc : ¬ c) (k' : Answered R (upToC k rule F (M <$> (B m).bind g) s) h a) :
    Answered R (upToC k rule F (M <$> ((if c then A else B) m).bind g) s) h a := by
  rw [if_neg hc]; exact k'

theorem ca_ite_t {G : Setup} (k : Kit G) (rule : Bool) {α β γ δ : Type} {R : Responder G} {c : Prop} [Decidable c]
    {A B : ByteBlame.Coordinator G δ} {m : ByteBlame.CoordRuns G}
    {g : δ × ByteBlame.CoordRuns G → Prog (ByteMove G ⊕ Option (Question G)) (Two ByteMove.Reply (Asks G)) γ}
    {F : CoordinatorProg G β → Log G → Prog (Call G) Reply α} {M : γ → β} {s : Log G} {h : Calls G} {a : α}
    (hc : c) (k' : Answered R (upToC k rule F (M <$> (A m).bind g) s) h a) :
    Answered R (upToC k rule F (M <$> ((if c then A else B) m).bind g) s) h a := by
  rw [if_pos hc]; exact k'

theorem ca_pbind_assoc {Q : Type} {Rq : Q → Type} {σ τ υ : Type} (p : Prog Q Rq σ) (f : σ → Prog Q Rq τ) (g : τ → Prog Q Rq υ) :
    (p.bind f).bind g = p.bind fun x => (f x).bind g := LawfulMonad.bind_assoc p f g

theorem ca_in0 (key : KeyInfo) (K : Size) (j : Party Tri) : j ∈ (Task.batch [caS0, caS1, caS2].toFinset key K).parties \ ∅ := ca_in key K j
theorem ca_upd_reply {G : Setup} (k : Kit G) (rule : Bool) (s : Log G) (c : ℕ) (a b : Bytes) (y : Option Bytes) :
    caUpd k rule s (.reply c a b) y =
      { s with cut := if rule then s.cut ∪ univ.filter (fun j => c ∈ s.dead ∧ s.parties[c]? = some j) else s.cut } := by
  have hr : decide (Rare (G := G) (.reply c a b) y) = false := decide_eq_false id
  rcases s with ⟨sa, sb, sc, sd⟩
  cases rule
  · simp [caUpd, Log.after, hr]
  · simp only [caUpd, Log.after, hr, Bool.or_false, if_true]
    congr 2
    ext j
    simp [Holds]

theorem ca_host (j : Party Tri) : kit.host j = j := rfl

theorem ca_misled_of (key : KeyInfo) (M : List (Finset (Party Tri))) (missed : Finset (Party Tri)) (hk : key.committee = 0)
    (hm : missed = {caS1, caS2}) :
    BlameFails 1 ((key, Selector.note key.committee ({ matched := M, allowed := [caS0, caS1, caS2] } : Selector Tri) taS { silent := taS }, [(taS, { silent := taS })], missed) : RunSummary Tri) := by
  rw [hk, hm]; exact ta_two key hk M
theorem ca_not_misled_of (key : KeyInfo) (M : List (Finset (Party Tri))) (missed : Finset (Party Tri)) (hk : key.committee = 0)
    (hm : missed = univ) :
    ¬ BlameFails 1 ((key, Selector.note key.committee ({ matched := M, allowed := [caS0, caS1, caS2] } : Selector Tri) taS { silent := taS }, [(taS, { silent := taS })], missed) : RunSummary Tri) := by
  rw [hk, hm]; exact ta_all key hk M

theorem ca_ite_none {c : Prop} [Decidable c] {X : Option Bytes} (h : X = none) : (if c then none else X) = none := by
  split <;> simp_all

theorem ca_ite_mem {j : Party Tri} {A B : Finset (Party Tri)} {X : Option Bytes} (h : j ∈ A) :
    (if j ∈ A ∪ B then none else X) = none := by
  rw [if_pos (Finset.mem_union_left _ h)]

end MoulinMajority.OnBytes.Witness
