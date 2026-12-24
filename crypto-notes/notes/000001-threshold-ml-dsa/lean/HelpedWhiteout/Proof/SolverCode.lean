import HelpedWhiteout.Proof.SolverPays
/-! # Weighted counts for the shared code, the public part, the parties' code and the front -/
noncomputable section
namespace HelpedWhiteout.Solver
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {Q α : Type} {R : Q → Type} {u : Q → ℕ} {a e k l m r t : ℕ}

/-! ## The shared code -/
section Shared
variable {hash : Bytes → Prog Q R Out} (hh : ∀ y, Pays u (hash y) k)
include hh
theorem pays_recompute (pk msg s) : Pays u (recompute hash pk msg s) (3 * k) :=
  .bind (a := k + k) (.bind (hh _) (fun _ => .done (hh _) fun _ => trivial) le_rfl) (fun _ => .done (hh _) fun _ => trivial) (by omega)
theorem pays_verified (pk) (f : Output w) : Pays u (verified hash pk f) (7 * w * k) :=
  .bind (pays_each fun _ => .bind (pays_recompute hh ..) (fun _ => .done (hh _) fun _ => trivial) le_rfl)
    (fun _ => .done (pays_each fun _ => pays_recompute hh ..) fun _ => trivial)
    (by have := Nat.mul_le_mul_right (7 * k) f.few; nlinarith)
theorem pays_challenged {com : Label G → Seed → Prog Q R (Dig × Pad G.b)} (hc : ∀ x sd, Pays u (com x sd) l) (A S rq sd) :
    Pays u (challenged A hash com S rq sd) (G.N * l + 2 * k) :=
  (pays_row _ fun _ => hc ..).bind (fun _ => pays_ite (Pays.map ((hh _).bind (fun _ => (hh _).done fun _ => trivial) le_rfl)) trivial)
    (by omega)
omit hh
variable {cell : (x : Cell G) → Prog Q R x.Ans} (hc : ∀ x, Pays u (cell x) k)
include hc
theorem pays_handsOut (x S) : Pays u (handsOut cell x S) (G.N * k) := .map (pays_row _ fun _ => hc _)
theorem pays_handsIn (J S i rq ct) : Pays u (handsIn cell J S i rq ct) (2 * (G.N * k)) :=
  .bind (pays_row _ fun _ => hc _) (fun _ => .done (pays_row _ fun _ => hc _) fun _ => trivial) (two_mul _).ge
theorem pays_lent (A x S) : Pays u (lent A cell x S) (k + G.N * k) :=
  (hc _).bind (fun _ => (pays_handsOut hc ..).done fun _ => trivial) le_rfl
end Shared

/-! ## The public part -/
/-- Weights for calls of the hash of commitments, other oracle calls, new pieces, openings, answers and tags. -/
def hooks (c a l r e t : ℕ) : Hook G → ℕ
  | .ask (.com ..) => c | .ask _ => a | .lend .. | .commit .. => l | .reveal .. => r | .answer .. => e | .tag _ | .check .. => t
def moves (c a m : ℕ) : Move G → ℕ | .ask (.com ..) => c | .ask _ => a | _ => m
section Desk
variable {c : ℕ}
theorem pays_within {u : Hook G → ℕ} {s : Mem G} {p x f} (h : Ok s x → ∀ b, Pays u (f b) m) : Pays u (within s p x f) m := by
  unfold within; split_ifs with o
  exacts [pays_elim trivial (h o), trivial]
theorem pays_allTrue (J v tag) : Pays (hooks c a l r e t) (allTrue (G := G) J v tag) (G.N * t) :=
  .map (pays_each fun _ => pays_ite (pays_call _ le_rfl) trivial)
theorem pays_step (h₁ : a + (G.most * l + G.N * t) ≤ m) (h₂ : a + r ≤ m) (h₃ : e ≤ m) (tr) (s : Mem G) (x : Move G) :
    Pays (hooks c a l r e t) (step tr s x) (moves c a m x) := by
  have tags {J : Finset (Party G)} {v : Party G → Word G} :
      Pays (hooks c a l r e t) (row J fun j => call (Hook.tag (v j)) : Code G _) (G.N * t) := pays_row _ fun _ => pays_call _ le_rfl
  have h₄ : G.N * t + 0 ≤ m := by omega
  cases x with
  | ask x => cases x <;> exact (pays_call _ le_rfl).map
  | peek => trivial
  | start => trivial
  | restore => trivial
  | hello => exact fun _ => pays_within fun _ _ => trivial
  | deal p r keep =>
    refine (pays_call _ le_rfl).bind (fun d => pays_within fun ok b => pays_ite ?_ trivial) h₁
    obtain ⟨_, -, sh, -⟩ := ok
    refine (pays_each (m := l) fun _ => ?_).bind (fun _ => tags.done fun _ => trivial)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ sh.2.2.2.1.2) _)
    exact pays_ite (pays_call _ le_rfl).map (pays_call _ le_rfl).map
  | admit => exact pays_within fun _ _ => pays_elim trivial fun _ => (pays_allTrue ..).bind (fun _ => pays_ite trivial trivial) h₄
  | reveal =>
    exact (pays_call _ le_rfl).bind (fun _ => pays_within fun _ _ => pays_elim trivial fun _ =>
      (pays_call _ le_rfl).done fun _ => trivial) h₂
  | answer => exact pays_within fun _ _ => pays_elim trivial fun _ => pays_elim trivial fun _ => (pays_call _ h₃).done fun _ => trivial
  | close => exact pays_within fun _ _ => pays_elim trivial fun _ => tags.bind (fun _ => trivial) h₄
  | settle =>
    exact pays_within fun _ _ => .bind (pays_elim trivial fun _ => pays_allTrue ..) (fun _ => pays_ite trivial trivial) h₄
theorem priced_desk (h₁ : a + (G.most * l + G.N * t) ≤ m) (h₂ : a + r ≤ m) (h₃ : e ≤ m) {last : Input G → Output w → Mem G → Code G α}
    {d : ℕ} (h : ∀ i f s, Pays (hooks c a l r e t) (last i f s) d) : Priced (desk last) (moves c a m) (hooks c a l r e t) k a d :=
  ⟨fun _ => (pays_call _ le_rfl).map, fun x _ => (pays_step h₁ h₂ h₃ _ _ x).up.map, fun _ _ => (h ..).up⟩
end Desk
def Hook.isAsk : Hook G → Bool | .ask _ => true | _ => false
def deskAns (_ : Unit) : (x : Move G) → Prog (Hook G ⊕ Empty) (Two Hook.Ans Nothing) x.Reply
  | .ask y => call (Sum.inl (Hook.ask y))
  | x => Prod.fst <$> up (step [] .start x)
theorem reads_desk (last : Input G → Output w → Mem G → Code G α) :
    (desk last).Reads Move.isAsk Hook.isAsk (fun _ => ()) deskAns id := by
  refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩ <;> cases x <;> cases hx
  exacts [rfl, weigh_below rfl le_rfl]

/-! ## The parties' code on private oracles -/
theorem pays_real (x : Hook G) (s) : Pays (fun _ => 1) (real x s) (hooks 1 1 (G.N + 1) 0 (3 * G.N + 2) 1 x) := by
  have one (y : Point G) : Pays (fun _ => 1) (call y : Prog _ Point.Ans _) 1 := pays_call _ le_rfl
  cases x with
  | ask y => cases y <;> exact (one _).map
  | lend => exact ((pays_lent (fun _ => one _) ..).mono (by simp [hooks, add_comm])).map
  | commit => exact fun _ _ => (one _).bind (b := 0) (fun _ => trivial) (Nat.le_add_left 1 G.N)
  | reveal => trivial
  | answer p i β rq sd =>
    refine (pays_challenged (fun _ => one _) (fun _ _ => one _) ..).bind (b := 2 * (G.N * 1)) (fun o => ?_) (by simp only [hooks]; omega)
    rcases o with _ | ⟨ct, c⟩
    exacts [trivial, pays_ite ((pays_handsIn (fun _ => one _) ..).done fun _ => trivial) trivial]
  | tag => exact (one _).map
  | check => exact (one _).map

/-! ## The front -/
/-- Weights for calls of the hash of commitments, calls of `H`, new pieces, bindings and answers in the sessions. -/
def calls (c a r e : ℕ) : Sessions.Call G → ℕ | .com .. => c | .h _ => a | .lend .. | .commit .. => 0 | .bind .. => r | .answer .. => e
theorem pays_outer {c : ℕ} (key) (x : Hook G) (s) :
    Pays (Sum.elim (calls c k r e) fun _ => k) (outer key x s) (hooks c k (G.N * k) r (e + 2 * (G.N * k)) k x) := by
  have side (z : Side G) : Pays (Sum.elim (calls c k r e) fun _ => k) (side z) k := pays_call _ le_rfl
  rcases x with (y | r | ⟨x, sd⟩ | ⟨k, x⟩) | _ | _ | _ | _ | _ | _
  · exact (pays_call _ le_rfl).map
  · exact (side _).map
  · exact (pays_call _ le_rfl).map
  · exact .map (pays_ite (side _) (side _))
  · exact (pays_call _ le_rfl).bind (fun _ => (pays_handsOut (fun _ => side _) ..).done fun _ => trivial) (Nat.zero_add _).le
  · exact .map (pays_call _ (Nat.zero_le _))
  · exact (pays_call _ le_rfl).map
  · refine (pays_call _ le_rfl).bind (fun o => ?_) le_rfl
    rcases o with _ | _ | ⟨ct, c, z⟩
    exacts [trivial, trivial, pays_ite ((pays_handsIn (fun _ => side _) ..).done fun _ => trivial) trivial]
  · exact (side _).map
  · exact (side _).map
theorem priced_outer {c : ℕ} : Priced (outerLayer G α) (hooks c k (G.N * k) r (e + 2 * (G.N * k)) k) (calls c k r e) k 0 0 :=
  ⟨fun _ _ => trivial, fun x _ => (pays_outer _ x _).map, fun _ _ => trivial⟩
def outerAns (key : Party G × Party G → Key) (x : Hook G) : Outer G x.Ans := Prod.fst <$> outer key x []
theorem reads_outer : (outerLayer G α).Reads Hook.isAsk Sessions.Call.isAsk (·.1) outerAns (max · 1) := by
  refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩ <;> rcases x with (y | r | ⟨x, sd⟩ | ⟨k, x⟩) | _ | _ | _ | _ | _ | _ <;> cases hx
  · rfl
  · rfl
  · rfl
  · simp only [outerLayer, outerAns, outer, Functor.map_map, id_map']; rfl
  · exact weigh_map _ (weigh_map _ (weigh_below rfl (le_max_left ..)))
  · exact weigh_map _ (weigh_map _ (weigh_side _ (le_max_right ..)))
  · exact weigh_map _ (weigh_map _ (weigh_below rfl (le_max_left ..)))
  · refine weigh_map _ (weigh_map _ ?_); split_ifs <;> exact weigh_side _ (le_max_right ..)
theorem uniform_side : Uniform (Side.law (G := G)) (kinds G) := by
  constructor <;> rintro (_ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ | _) <;> first | exact ⟨inferInstance, inferInstance, rfl⟩ | simp [kinds]
theorem uniform_point : Uniform (Point.law (G := G)) (kinds G) := by
  constructor <;> rintro (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) <;> first | exact ⟨inferInstance, inferInstance, rfl⟩ | simp [kinds]
end HelpedWhiteout.Solver
