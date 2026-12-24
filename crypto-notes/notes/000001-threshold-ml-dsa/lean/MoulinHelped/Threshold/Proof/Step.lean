import MoulinHelped.Proof.Approvals.Plan
import MoulinHelped.Proof.FlowBase
import MoulinHelped.Proof.LinkMachBase
import MoulinHelped.Threshold.Statement
open Common.Threshold
noncomputable section
namespace MoulinHelped.Threshold
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (Does early late pubs Flew)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (o : Oracles)

def res (who : Option (Party G)) (a : Ask G) (z : GameState G) : X (a.Ans × GameState G) := (a.serve who).serve core z
def viewOf (z : GameState G) : View G :=
  ⟨z.1.tags, z.1.runs.length, z.2.tags, z.2.runs.map (·.log.head?.elim .other (·.1.step)), pubs z⟩
theorem res_look (who) (z : GameState G) : res who .look z = pure (viewOf z, z) := rfl
def Acts (i : Party G) (x : Act G) (z : GameState G) (y : Response G) (z' : GameState G) : Prop := match x with
  | .start t => Does o (.start i t) z y z' | .reply c r p => Does o (.reply c r p) z y z' | .stop c => Does o (.abort c) z y z'
  | .next c r p => Does o (.online (.next c r p)) z y z' | .sign c ts m => Does o (.online (.sign c ts m)) z y z'
  | .brief c ts m x => Does o (.online (.fastSign c ts m x)) z y z' | .onward c r x => Does o (.online (.fastNext c r x)) z y z'
theorem at_act (i : Party G) (x : Act G) (z : GameState G) : At o (fun r => Acts o i x z r.1 r.2) (res (some i) (.act x) z) := by
  cases x <;> exact at_bind (P := fun r => r ∈ (fixed o (core _ z)).support) (fun _ m => m) fun _ u => at_pure u
theorem serve_ask {σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q)
    (k : R x → Prog Q R α) (s : σ) : (call x >>= k).serve h s = h x s >>= fun r => (k r.1).serve h r.2 := rfl
theorem at_look {P : α × GameState G → Prop} {who z} {k : View G → Prog (Ask G) Ask.Ans α} (h : At o P ((k (viewOf z)).serve (res who) z)) :
    At o P ((call Ask.look >>= k).serve (res who) z) := by rw [serve_ask, res_look]; exact h
theorem at_do {P : α × GameState G → Prop} {i z x} {k : Response G → Prog (Ask G) Ask.Ans α}
    (h : ∀ y z', Acts o i x z y z' → At o P ((k y).serve (res (some i)) z')) : At o P ((call (Ask.act x) >>= k).serve (res (some i)) z) := by
  rw [serve_ask]; exact at_bind (at_act o i x z) fun r u => h r.1 r.2 u
theorem steps_length (z : GameState G) : (viewOf z).steps.length = (late z).length := by simp [viewOf, late]

abbrev Result (G : Setup) := (Out G × List (Note (types G))) × Machine G
inductive Trans (i : Party G) (n : ℕ) (m : Machine G) (z : GameState G) : Command (types G) ⊕ In G → Result G → GameState G → Prop
  | idle (x) : Trans i n m z x (((.quiet, none), []), m) z
  | begin (t y z') : Does o (.start i t) z y z' →
      Trans i n m z (.inl (commandOf t)) (((y, none), []), if sent y then (n, .early (early z).length ⟨t, []⟩) :: m else m) z'
  | wave (x msg sid ts n₀ c d y z') : (n₀, .late c d true) ∈ m → d.sid = some sid → (i ∉ d.task.signers ∨ ∃ S key K, d.task = .batch S key K ∧
      x = .inl (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts false⟩)) → Does o (.online (.sign c ts msg)) z y z' →
      Trans i n m z x (((y, none), []), if sent y then (n, .late (late z).length d false) :: m else m) z'
  | opening (S key K msg sid ts n₀ c d) : (n₀, .late c d true) ∈ m → d.sid = some sid → d.task = .batch S key K →
      Trans i n m z (.inl (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts true⟩))
        (((.quiet, none), []), (n, .opening c d ts msg) :: m) z
  | brief (c d ts msg x y z' e) : m.lookup n = some (.opening c d ts msg) → Does o (.online (.fastSign c ts msg x)) z y z' →
      Trans i n m z (.inr (.pad x)) (((y, none), []), (n, if sent y then .short e else .over) :: m) z'
  | onward (c r x y z' rel) : r.request.1 = [] → Does o (.online (.fastNext c r x)) z y z' → (∀ x ∈ rel, x = .release ()) →
      Trans i n m z (.inr (.onward r x)) (((y, none), rel), m) z'
  | early (c d r p y z') : m.lookup n = some (.early c d) → r.request.1 = [] → Does o (.reply c r p) z y z' →
      Trans i n m z (.inr (.reply r p)) (((y, none), []), (n, if (late z).length < (late z').length then
        .late (late z).length (⟨d.task, r :: d.past⟩ : Transcript G).afterCommit true else if sent y then .early c ⟨d.task, r :: d.past⟩ else .over) :: m) z'
  | late (c d b r p y z' key rel) : m.lookup n = some (.late c d b) → r.request.1 = [] → Does o (.online (.next c r p)) z y z' →
      key = (if (pubs z).length < (pubs z').length then (pubs z').head?.map (·.2) else none) → (∀ x ∈ rel, x = .release ()) →
      Trans i n m z (.inr (.reply r p)) (((y, key), key.toList.map (fun k => .key (holding G k).key) ++ rel), m) z'
  | stop (c d y z') : m.lookup n = some (.early c d) → Does o (.abort c) z y z' →
      Trans i n m z (.inr .stop) (((y, none), []), (n, .over) :: m) z'
attribute [local irreducible] res in
theorem at_step (i : Party G) (n : ℕ) (m : Machine G) (z : GameState G) (x) :
    At o (fun r => Trans o i n m z x r.1 r.2) ((step i m n x).serve (res (some i)) z) := by
  have idle' (x) : At o (fun r => Trans o i n m z x r.1 r.2) ((idle m).serve (res (some i)) z) := at_pure (.idle x)
  have begin' (c t) : At o (fun r => Trans o i n m z (.inl c) r.1 r.2)
      ((if c = commandOf t then begin m n t else idle m).serve (res (some i)) z) := by
    split_ifs with e
    swap; · exact idle' _
    subst e
    refine at_look o (at_do o fun y z' u => at_pure ?_)
    have := Trans.begin (o := o) (n := n) (m := m) t y z' u
    rwa [show (early z).length = z.1.runs.length from List.length_map _] at this
  have wave' (x msg) (sid : SessionId G) (ts) (n₀ c : ℕ) (d : Transcript G) (h₁ : (n₀, .late c d true) ∈ m) (h₂ : d.sid = some sid)
      (h₃ : i ∉ d.task.signers ∨ ∃ S key K, d.task = .batch S key K ∧ x = .inl (.sign ⟨holding G key, d.task.signers, msg, .attempts sid ts false⟩)) :
      At o (fun r => Trans o i n m z x r.1 r.2) ((wave m n c d ts msg).serve (res (some i)) z) := by
    refine at_look o (at_do o fun y z' u => at_pure ?_)
    have := Trans.wave (o := o) (i := i) (n := n) (m := m) x msg sid ts n₀ c d y z' h₁ h₂ h₃ u
    rwa [← steps_length] at this
  rcases x with (⟨c, t | _ | _⟩ | ⟨h, c, t | _ | _⟩ | ⟨h, S, msg, _ | ⟨sid, ts, b⟩ | _⟩ | _ | t | _ | ⟨sid, ts, msg⟩) | ⟨r, p⟩ | _ | x | ⟨r, x⟩
  all_goals try first | exact idle' _ | exact begin' _ _
  · show At o _ ((if i ∈ S then sign m n _ sid ts b else idle m).serve _ z)
    split_ifs
    swap; · exact idle' _
    unfold sign
    split
    swap; · exact idle' _
    rename_i n₀ c d b' e
    have s := of_decide_eq_true (List.find?_some (p := fun x : ℕ × Run G => decide (Serves _ sid x.2)) e)
    cases b'
    · exact s.elim
    obtain ⟨s₁, S', key, K, s₂, s₃, s₄⟩ := s
    obtain rfl : h = holding G key := s₃
    obtain rfl : S = d.task.signers := s₄
    cases b
    exacts [wave' _ _ sid _ n₀ _ _ (List.mem_of_find?_eq_some e) s₁ (.inr ⟨S', key, K, s₂, rfl⟩),
      at_pure (.opening S' key K msg sid ts n₀ c d (List.mem_of_find?_eq_some e) s₁ s₂)]
  · show At o _ ((assist i m n sid ts msg).serve _ z)
    unfold assist
    split
    swap; · exact idle' _
    rename_i n₀ c d b' e
    have s := of_decide_eq_true (List.find?_some (p := fun x : ℕ × Run G => decide (Helps i sid x.2)) e)
    cases b'
    exacts [s.elim, wave' _ _ sid _ n₀ _ _ (List.mem_of_find?_eq_some e) s.1 (.inl s.2)]
  · show At o _ ((if r.request.1 = [] then hear m n r p else idle m).serve _ z)
    split_ifs with w
    swap; · exact idle' _
    unfold hear
    split
    · rename_i c d e
      refine at_look o (at_do o fun y z' u => at_look o (at_pure ?_))
      have := Trans.early (o := o) (i := i) c d r p y z' e w u
      rwa [← steps_length, ← steps_length] at this
    · rename_i c d b e
      refine at_look o (at_do o fun y z' u => at_look o (at_pure ?_))
      have := Trans.late (o := o) (i := i) c d b r p y z' _ [] e w u rfl nofun
      rwa [List.append_nil] at this
    · exact idle' _
  · show At o _ ((match m.lookup n with
      | some (.early c _) => do let y ← call (Ask.act (.stop c)); pure (((y, none), []), (n, .over) :: m)
      | _ => idle m : Code G).serve _ z)
    split
    · rename_i c d e
      exact at_do o fun y z' u => at_pure (.stop c d y z' e u)
    · exact idle' _
  · show At o _ ((padded m n x).serve _ z)
    unfold padded
    split
    · rename_i c d ts msg e
      exact at_look o (at_do o fun y z' u => at_pure (.brief c d ts msg x y z' _ e u))
    · exact idle' _
  · show At o _ ((if r.request.1 = [] then onward m n r x else idle m).serve _ z)
    split_ifs with w
    swap; · exact idle' _
    unfold onward
    split
    · exact at_do o fun y z' u => at_pure (.onward _ r x y z' [] w u nofun)
    · exact idle' _
end MoulinHelped.Threshold
