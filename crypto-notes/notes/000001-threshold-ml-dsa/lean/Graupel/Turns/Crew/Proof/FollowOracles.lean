import Graupel.Turns.Crew.Proof.FollowBase
/-! # Graupel by turns: calls of the oracles keep the relation -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β Q : Type} {R : Q → Type}

theorem xor_val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
theorem xor_cancel {n : ℕ} (a b : Fin n → Fin 256) : xor (xor a b) b = a := funext fun i => Fin.ext (by
  rw [xor, xor, xor_val, xor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
theorem xor_zero {n : ℕ} (a : Fin n → Fin 256) : xor a 0 = a := funext fun i => Fin.ext (by rw [xor, xor_val]; exact Nat.xor_zero _)
theorem zero_xor {n : ℕ} (a : Fin n → Fin 256) : xor 0 a = a := funext fun i => Fin.ext (by rw [xor, xor_val]; exact Nat.zero_xor _)
theorem eval_leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (g : (x : Q) → R x) : P (eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => exact ih _ (h _)
theorem eval_only {P : Q → Prop} {p : Prog Q R α} (h : Only P p) {a a' : (x : Q) → R x} (e : ∀ x, P x → a x = a' x) :
    eval a p = eval a' p := by
  induction p with
  | ret _ => rfl
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => rw [eval_ask, eval_ask, ← e x h.1]; exact ih _ (h.2 _)
theorem sender_eq {i j k : Party} (lo : min i j = min k i) (hi : max i j = max k i) (ne : j ≠ i) : k = j := by
  rcases le_total i j with a | a <;> rcases le_total k i with b | b <;> simp only [a, b, min_eq_left, min_eq_right, max_eq_left,
    max_eq_right] at lo hi <;> simp_all

/-! ## Gate values and approval values on both sides -/
def Valued : Call E ⊕ Extra → Prop | .inl (.prf _ (.gate ..)) | .inr (.approval ..) => True | _ => False
theorem valued_among (D : Finset Party) {f : Party → Code E Key} (h : ∀ j, Only Valued (f j) ∧ NoDraw (f j)) :
    Only Valued (among D f) ∧ NoDraw (among D f) :=
  ⟨only_each fun j => .ite (h j).1.map trivial, noDraw_each fun j => by split_ifs; exacts [noDraw_map _ (h j).2, trivial]⟩
theorem valued_gate (p : Secrets) (v j k) : Only Valued (gateValue (E := E) p v j k) ∧ NoDraw (gateValue (E := E) p v j k) :=
  ⟨only_call trivial, fun _ => trivial⟩
theorem valued_approval (p : Secrets) (rid S μ j k) :
    Only Valued (approvalValue (E := E) p rid S μ j k) ∧ NoDraw (approvalValue (E := E) p rid S μ j k) :=
  ⟨only_call trivial, fun _ => trivial⟩
theorem valued_keys (p : Secrets) (x) : Only Valued (maskKeys (E := E) p x) ∧ NoDraw (maskKeys (E := E) p x) :=
  ⟨(valued_among _ fun _ => valued_gate ..).1.bind fun _ => (valued_among _ fun _ => valued_approval ..).1.map,
    noDraw_bind (valued_among _ fun _ => valued_gate ..).2 fun _ => noDraw_map _ (valued_among _ fun _ => valued_approval ..).2⟩
variable (g : (c : Cells) → c.Ans)
theorem noDraw_answers (p : Secrets) (x) : NoDraw (answers F C true p x) := by
  rcases x with (z | y | ⟨j, y⟩) | q | ⟨j, y⟩ <;> simp only [answers, routed, keyed]
  · exact fun _ => trivial
  · trivial
  · split_ifs; exacts [trivial, by rcases y with _ | _ | ⟨_, _, u, _⟩ <;> first | exact fun _ => trivial | cases u <;> exact fun _ => trivial]
  · exact fun _ => trivial
  · split_ifs; exacts [trivial, fun _ => trivial]
theorem under_valued (p : Secrets) {c : Code E α} (h : Only Valued c ∧ NoDraw c) (s : Under F Z) (X) :
    under C g (valued C (bareSecrets C p) c) s X = X (eval g (c.via (answers F C true p))) s := by
  have one {x} (v : Valued x) : let r := valued (F := F) (Z := Z) C (bareSecrets C p) (call x)
      Only Calm r ∧ NoDraw r ∧ eval (calm g) r = eval g (answers F C true p x) := by
    rcases x with (_ | _ | ⟨j, _ | _ | _⟩) | _ | ⟨j, y⟩ <;> first | exact v.elim | skip
    all_goals
      simp only [valued, Common.via_call, answers, routed, keyed, bareSecrets]
      split_ifs
      exacts [⟨trivial, trivial, rfl⟩, ⟨calm_read _, fun _ => trivial, rfl⟩]
  simp only [valued, Common.via_call] at one
  obtain ⟨o, n⟩ := h
  rw [under_calm C g (p := valued C (bareSecrets C p) c) ?_ (o.via fun x v => (one v).1), valued, eval_via, eval_via,
    eval_only o fun x v => (one v).2.2]
  clear X
  unfold valued
  induction c with
  | ret a => trivial
  | draw q k ih => exact n
  | ask x k ih => exact noDraw_bind (one o.1).2.1 fun v => ih v (o.2 v) (n v)

/-! ## The opener from Graupel's messages -/
variable {table handle} {state : Party → State E} {u : Late} {γ : Ghost E} {side : Side E}
theorem unmasked_eq (one : OneSet) (sound : Sound F Z C handle state u γ) (apart : Apart F.toPrimitives γ.hashed)
    (gates : ∀ e ∈ γ.opened, (side.below e.party (F.hash e.high)).2.2 = gatesOf F C g (state e.party).secrets e id)
    {e : Record} (he : e ∈ γ.opened) (opens : u.Open C handle (e.session F)) {a} {o : Opener} {m}
    (own : side.below e.party (F.hash e.high) = (F.hash e.low, m, gatesOf F C g (state e.party).secrets e id))
    (masked : m a = some (xor o (maskOf F C g (state e.party).secrets e a))) (s : Under F Z) (X) :
    under C g (unmasked C (bareSecrets C (state e.party).secrets) side (e.session F) a) s X = X o s := by
  rw [under_calm C g (p := unmasked ..) (fun _ => trivial) (calm_ask _).map]
  refine congrArg (X · s) ?_
  have keys : (fun j => if j ∉ e.crew.erase e.party then none else if j ∉ C then (side.below j (F.hash e.high)).2.2 e.party else
      some (F.prf ((bareSecrets C (state e.party).secrets).keys j) (.gate (min e.party j) (max e.party j) (F.hash e.low) e.party))) =
      gatesOf F C g (state e.party).secrets e fun _ => e.party := by
    funext j
    by_cases m : j ∈ e.crew.erase e.party
    swap; · rw [if_pos m, gatesOf, if_neg m]
    rw [if_neg (not_not.2 m), gatesOf, if_pos m, told]
    by_cases bad : j ∈ C
    · simp only [bad, not_true, if_true, if_false, bareSecrets]
    obtain ⟨e', he', lo, hi, m', v⟩ := sound.gates _ _ _ _ (opens _ ⟨j, bad, .inl ⟨m, rfl⟩⟩)
    obtain rfl := sender_eq lo hi (mem_erase.1 m).1
    obtain ⟨a1, -, a2, -, a3⟩ := (one E F Z C handle state u γ sound apart e he e' he').1 v
    have low : F.hash e'.low = F.hash e.low := by rw [Record.low, Record.low, a1, a2, a3]
    have hp := (sound.records e he).1
    have m' : e.party ∈ e'.crew.erase e'.party := m'
    rw [if_pos bad, if_neg bad, show F.hash e.high = F.hash e'.high from v, gates e' he', gatesOf, if_pos m', told, if_neg hp,
      (sound.secrets _ hp).1, (sound.secrets _ bad).1, low, min_comm, max_comm]
    rfl
  show xor (((side.below e.party (F.hash e.high)).2.1 a).getD 0) (oraOf g (.gate (side.below e.party (F.hash e.high)).1 e.party
    (xorAll fun j => if j ∉ e.crew.erase e.party then none else if j ∉ C then (side.below j (F.hash e.high)).2.2 e.party else
      some (F.prf ((bareSecrets C (state e.party).secrets).keys j) (.gate (min e.party j) (max e.party j)
        (side.below e.party (F.hash e.high)).1 e.party))) a)) = o
  rw [show (side.below e.party (F.hash e.high)).1 = F.hash e.low by rw [own], keys, own]
  dsimp only
  rw [masked]
  exact xor_cancel ..
theorem under_read (z) (s : Under F Z) (X) : under C g (read z) s X = X (g (.inr (.inl z))) s :=
  under_calm C g (p := read z) (fun _ => trivial) (calm_read _) ..

variable {c : Config (scheme F Z)} {d : Low F Z} {w : Config (scheme F Z)}
theorem Rel.copy (h : Rel F Z C g table handle c u γ d w side) {i} (hi : i ∉ C) :
    (w.state i : State E).secrets = bareSecrets C (c.state i : State E).secrets := by
  rw [h.copies i hi, h.lowered i hi]; rfl
theorem Rel.apart (h : Rel F Z C g table handle c u γ d w side) : Apart F.toPrimitives γ.hashed :=
  fun x a y b => h.hashed.2 x (h.hashed.1 a) y (h.hashed.1 b)
theorem oracles : Oracles := fun keeps one E F Z C g table handle z ⟨c, u, γ⟩ ⟨⟨w, side⟩, d, l⟩ X X' h le _ _ => by
  have h : Rel F Z C g table handle c u γ d w side := h
  have kept := eval_leaves ((keeps E F Z C _ _ call lowCell handle c.state u γ h.sound).1 z) g
  have plain {r} : X (r, c, u, γ) ≤ X' (r, (w, side), d, l) := le _ _ _ h
  rw [right_eq, hosting, under_map, leftHost, hosting, fixed_map, avg_map]
  simp only [Ghost.answer, Common.via_self] at kept ⊢
  rcases z with z | q
  · exact (avg_pure ..).trans_le (plain.trans_eq (under_calm C g (p := (·, side) <$> ask z) (fun _ => trivial) (calm_ask _).map (d, l)
      fun a s => X' (a.1, (w, a.2), s)).symm)
  simp only [Late.answer, answer] at kept ⊢
  have base : avg (fixed g ((fun y => (y.1, y.2, γ)) <$> (·, u) <$> ownCell (.base q))) ((X ∘ fun y => (y.1, c, y.2))) ≤
      under C g ((·, side) <$> read (.base q)) (d, l) fun a s => X' (a.1, (w, a.2), s) :=
    (avg_pure ..).trans_le (plain.trans_eq (under_calm C g (p := (·, side) <$> read (.base q)) (fun _ => trivial) (calm_read _).map (d, l)
      fun a s => X' (a.1, (w, a.2), s)).symm)
  by_cases hi : q.session.party ∈ C
  · rw [if_neg fun v => v.1 hi, if_neg fun v => v.1 hi]; exact base
  have hd := (h.sound.secrets _ hi).2
  rw [h.copy g hi, show (bareSecrets C _).handle = handle from hd]
  rw [hd] at kept ⊢
  have same : side.Open C handle q.session ↔ u.Open C handle q.session := by rw [Side.Open, h.same.2.1]; rfl
  by_cases op : u.Open C handle q.session
  swap; · rw [if_neg fun v => op v.2, if_neg fun v => op (same.1 v.2)]; exact base
  rw [if_pos ⟨hi, op⟩] at kept
  rw [if_pos ⟨hi, op⟩, if_pos ⟨hi, same.2 op⟩, under_bind, show maskKeys (bareSecrets C (c.state q.session.party : State E).secrets)
      q.session = maskKeys (c.state q.session.party : State E).secrets q.session from rfl,
    under_valued g _ (valued_keys ..), Proof.Text.then_map, fixed_bind,
    fixed_eval g (noDraw_via (valued_keys ..).2 (noDraw_answers _)), PMF.pure_bind]
  rw [eval_map, eval_bind] at kept
  by_cases key : eval g ((maskKeys (c.state q.session.party : State E).secrets q.session).via
    (answers F C true (c.state q.session.party : State E).secrets)) = q.keys
  swap; · rw [if_neg key, if_neg key]; exact base
  rw [if_pos key] at kept
  rw [if_pos key, if_pos key, under_bind, under_read]
  refine (avg_pure ..).trans_le ?_
  have next : Rel F Z C g table handle c { u with touched := (q.session, q.attempt) :: u.touched } γ d w
      { side with touched := (q.session, q.attempt) :: side.touched } :=
    { h with
      logs := { h.logs with }
      sound := kept.1
      same := ⟨h.same.1, h.same.2.1, congrArg _ h.same.2.2.1, h.same.2.2.2⟩ }
  split_ifs with flip
  · obtain ⟨e, he, ex, ea⟩ := h.flipped _ _ flip
    obtain ⟨o, own, hides⟩ := h.below e he
    have := hides _ ea
    rw [← ex, if_pos flip] at this
    have eq := unmasked_eq g one h.sound h.apart (fun e he => let ⟨_, v, _⟩ := h.below e he; congrArg (·.2.2) v) he (ex ▸ op) own
      (if_pos ea) (d, l)
    rw [← ex, show e.party = q.session.party by rw [ex]; rfl] at eq
    rw [under_bind, eq, under_pure, ← this]
    exact le _ _ _ next
  · have : u.hides q.session q.attempt = 0 := (h.sound.hides _ _).elim id fun ⟨e, he, ex, ea⟩ => by
      obtain ⟨o, -, hides⟩ := h.below e he
      have := hides _ ea
      rwa [← ex, if_neg flip] at this
    rw [under_bind, under_pure, under_pure, ← this]
    exact le _ _ _ next
end Graupel.Turns.Crew.Follow
