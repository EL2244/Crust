import Consensus.Witness.Check
/-! A log that passes the tests is an outcome of the game, for the adversary that makes its calls in order. -/
noncomputable section
namespace Consensus.Witness
open Common
variable {α β σ Q : Type} {R : Q → Type}

/-- The closed program can return x. -/
def Can : Closed α → α → Prop
  | .ret a, x => x = a
  | .draw p k, x => ∃ b ∈ p.support, Can (k b) x
  | .ask y _, _ => y.elim
theorem can_law : ∀ (p : Closed α) (x : α), Can p x → x ∈ (Env.closed.law p).support := by
  have : ∀ (p : Closed α) (x : α), Can p x → (x, ()) ∈ (lawWith Env.closed.answer p ()).support := by
    intro p x
    induction p with
    | ret a => rintro rfl; exact (PMF.mem_support_pure_iff ..).2 rfl
    | draw p k ih => rintro ⟨b, hb, h⟩; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b h⟩
    | ask y => exact y.elim
  intro p x h
  exact (PMF.mem_support_bind_iff ..).2 ⟨(), (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_map_iff ..).2 ⟨_, this p x h, rfl⟩⟩
theorem can_bind {p : Closed α} {f : α → Closed β} {a x} (h : Can p a) (h' : Can (f a) x) : Can (p.bind f) x := by
  induction p with
  | ret b => cases h; exact h'
  | draw p k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask y => exact y.elim
theorem can_serve_bind {h : (x : Q) → σ → Closed (R x × σ)} {p : Prog Q R α} {f : α → Prog Q R β} {s a s' x}
    (h1 : Can (p.serve h s) (a, s')) (h2 : Can ((f a).serve h s') x) : Can ((p.bind f).serve h s) x := by
  induction p generalizing s with
  | ret b => cases h1; exact h2
  | draw p k ih => obtain ⟨b, hb, h1⟩ := h1; exact ⟨b, hb, ih b h1⟩
  | ask y k ih =>
    have : ∀ (m : Closed (R y × σ)), Can (m.bind fun r => (k r.1).serve h r.2) (a, s') →
        Can (m.bind fun r => ((k r.1).bind f).serve h r.2) x := by
      intro m
      induction m with
      | ret r => exact ih r.1
      | draw p k' ih' => rintro ⟨b, hb, c⟩; exact ⟨b, hb, ih' b c⟩
      | ask y => exact y.elim
    exact this _ h1

/-- The adversary that makes these calls in order. -/
def script : List Call → Adversary
  | [] => .ret ()
  | c :: cs => .ask c fun _ => script cs
/-- The reply is one that the toy store can give. -/
def replyB (n : ℕ) (log : Log) : Call × Option Bytes → Bool
  | (.draw, r) => (keys log).length < n && (r.map (·.length)) == some 1
  | (.vote i .., r) | (.other i _, r) | (.corrupt i, r) => r == (keys log)[i]? && r.isSome
  | (_, r) => r == none
def repliesB (n : ℕ) : Log → Bool
  | [] => true
  | x :: early => replyB n early x && repliesB n early

variable {L n : ℕ} {z : Header}
theorem can_shows (l : List KeyCall) (hl : ∀ k ∈ l, ∃ a b c, k = .shown a b c) (ks tr) :
    ∃ tr', Can ((l.forM fun k => (fun _ => ()) <$> call k : Keyed Unit).serve (store toy n) (ks, tr)) ((), ks, tr') := by
  induction l generalizing tr with
  | nil => exact ⟨tr, rfl⟩
  | cons k l ih =>
    obtain ⟨a, b, c, rfl⟩ := hl k (by simp)
    obtain ⟨tr', h⟩ := ih (fun k m => hl k (by simp [m])) (.shown a b c :: tr)
    exact ⟨tr', h⟩
theorem can_act (log : Log) (c r) (h : replyB n log (c, r) = true) (tr) :
    ∃ tr', Can ((c.act (chain L z)).serve (store toy n) ((keys log).map fun k => (k, k), tr))
      (r, (keys ((c, r) :: log)).map fun k => (k, k), tr') := by
  cases c with
  | draw =>
    simp only [replyB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨b, rfl⟩ : ∃ b, r = some [b] := by
      rcases r with _ | _ | ⟨b, _ | _⟩ <;> simp at h
      exact ⟨b, rfl⟩
    refine ⟨.draw :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.length_map, h.1, if_true]
    refine ⟨([b], [b]), ?_, ?_⟩
    · exact (PMF.mem_support_map_iff ..).2 ⟨b, by simp, rfl⟩
    · simp [Can, Prog.bind, Function.comp, keys]
  | vote i T j s g =>
    simp only [replyB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨h, k, rfl⟩ := h
    refine ⟨.sign i (message toy T j s) :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.getElem?_map, ← h, Option.map_some]
    exact ⟨some k, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  | other i m =>
    simp only [replyB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨h, k, rfl⟩ := h
    refine ⟨.sign i m :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.getElem?_map, ← h, Option.map_some]
    exact ⟨some k, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  | corrupt i =>
    simp only [replyB, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨h, k, rfl⟩ := h
    refine ⟨.leak i :: tr, ?_⟩
    simp only [Call.act, call, Prog.serve, store, List.getElem?_map, ← h, Option.map_some]
    rfl
  | _ => simp only [replyB, beq_iff_eq] at h; subst h; exact ⟨tr, rfl⟩
theorem can_script (todo done : Log) (hs : Sound (chain L z) (todo.reverse ++ done))
    (hr : repliesB n (todo.reverse ++ done) = true) (tr) :
    ∃ st, Can (((script (todo.map (·.1))).serve (answer (chain L z)) done).serve (store toy n)
      ((keys done).map fun k => (k, k), tr)) (((), todo.reverse ++ done), st) := by
  induction todo generalizing done tr with
  | nil => exact ⟨_, rfl⟩
  | cons x todo ih =>
    obtain ⟨c, r⟩ := x
    rw [List.reverse_cons, List.append_assoc] at hs hr ⊢
    have ok : Allowed (chain L z) done c := hs c r done (List.suffix_append _ _)
    have rp : replyB n done (c, r) = true := by
      generalize todo.reverse = l at hr
      induction l with
      | nil => exact (Bool.and_eq_true_iff.1 hr).1
      | cons _ _ ih => exact ih (Bool.and_eq_true_iff.1 hr).2
    obtain ⟨t1, h1⟩ := can_shows (n := n) (c.shows (chain L z)) (by
      rw [← shows_real, shows_eq]; simp only [List.mem_map]; rintro k ⟨x, _, rfl⟩; exact ⟨_, _, _, rfl⟩)
      ((keys done).map fun k => (k, k)) tr
    obtain ⟨t2, h2⟩ := can_act (L := L) (z := z) done c r rp t1
    obtain ⟨st, h3⟩ := ih ((c, r) :: done) hs hr t2
    refine ⟨st, ?_⟩
    simp only [List.map_cons, script, Prog.serve, answer, ok, if_true]
    exact can_serve_bind (a := (r, (c, r) :: done)) (can_serve_bind h1 (can_serve_bind h2 rfl)) h3
theorem in_support (steps : Log) (hs : Sound (chain L z) steps.reverse) (hr : repliesB n steps.reverse = true) :
    steps.reverse ∈ (Env.closed.law (play (chain L z) n (script (steps.map (·.1))))).support := by
  obtain ⟨st, h⟩ := can_script (n := n) steps [] (by simpa using hs) (by simpa using hr) []
  rw [List.append_nil] at h
  exact can_law _ _ (can_bind (can_serve_bind h rfl) rfl)

end Consensus.Witness
