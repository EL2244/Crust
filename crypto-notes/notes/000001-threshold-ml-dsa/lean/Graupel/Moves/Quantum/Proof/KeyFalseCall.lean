import Graupel.Moves.Quantum.Proof.KeyFalseCalm
/-! # One call in two phases: the reads whose inputs are fixed, and that of a new coin key -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (i : ℕ) {N : Naming L kem} {g g' : Val L kem} {v : Vault L kem}
  {l : List (Mark L kem.CT)} {x : Door L kem} {h : Label L kem.CT} {k : Key} {y : PrfIn kem.CT}

/-- The events of the first phase, and the ledger after it. -/
def opening (v : Vault L kem) : Door L kem → List (Event L kem.CT)
  | .key s _ c => (firsts F v s c).flatMap fun r => marks v s r.1 r.2.1 r.2.2
  | .ask k x => [.asked k x]
  | _ => []
def early (v : Vault L kem) (l : List (Mark L kem.CT)) (x : Door L kem) : List (Mark L kem.CT) := (opening F v x).map .event ++ (warned l v x ++ l)
theorem news_split (g : Val L kem) (v x) : ∃ q, news F g x v = q ++ opening F v x ∧ ∀ h k y, .used h k y true ∈ q →
    ∃ s share a b, x = .fall s share ∧ h = .hk s ∧ y = .coinKey a b := by
  rcases x with ⟨s, ek, c⟩ | _ | ⟨s, share⟩ | _ | _
  · have no {h k y} : .used h k y true ∉ closing g v s ek c := by cases c <;> simp [closing]
    by_cases o : Keeps c
    · cases c <;> try exact o.elim
      refine ⟨_ ++ _, (news_key ..).trans (List.append_assoc ..).symm, fun h k y m => (List.mem_append.1 m).elim (absurd · no) fun m => ?_⟩
      rcases mem_marks m with ⟨e, -⟩ | ⟨_, -, ⟨-, -, z⟩ | ⟨e, -⟩⟩
      exacts [(nomatch e), absurd trivial z, (nomatch e)]
    · exact ⟨_, by rw [news_key, reads_plain F g v s o]; rfl, fun _ _ _ m => absurd m no⟩
  · exact ⟨[], rfl, nofun⟩
  · refine ⟨_, (List.append_nil _).symm, fun h k y m => ?_⟩
    simp only [news] at m
    cases z : v.origin s <;> simp only [z, Option.elim, List.mem_singleton, List.not_mem_nil] at m
    cases m; exact ⟨_, _, _, _, rfl, rfl, rfl⟩
  all_goals exact ⟨[], rfl, nofun⟩
theorem early_suffix (g : Val L kem) (v l x) : early F v l x <:+ added F g x (v, l) ++ l := by
  obtain ⟨q, e, -⟩ := news_split F g v x
  simp only [added, early, e, List.map_append, List.append_assoc]
  exact (List.suffix_append ..).trans (List.suffix_append ..)
theorem suffix_early (v l x) : warned l v x ++ l <:+ early F v l x := List.suffix_append ..
theorem firsts_plain {s c r} (m : r ∈ firsts F v s c) : ¬ Coined r.2.2 := by
  rcases c with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | _ | _ | _ <;> simp only [firsts, reads] at m
  case link => cases z : (v.ring s).sent n k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact id
  case keep => obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact id
  all_goals cases List.mem_singleton.1 m; exact id
theorem claims_cases {e : Mark L kem.CT} (a : e.Claims h k y) : e = .event (.used h k y true) ∨ ∃ s b c, e = .kept s k b c ∧ h = .hk s ∧ y = .coinKey b c := by
  unfold Mark.Claims at a
  split at a
  · obtain ⟨rfl, rfl, rfl⟩ := a; exact .inl rfl
  · obtain ⟨rfl, rfl, rfl⟩ := a; exact .inr ⟨_, _, _, rfl, rfl, rfl⟩
  · exact a.elim
/-- A new read under a hidden name in the first phase. -/
theorem claimed_early (a : Claimed (early F v l x) h k y) : Claimed l h k y ∨ v.Hidden h ∧ (some h, k, y) ∈ raws F v x := by
  obtain ⟨e, m, a⟩ := a
  rcases List.mem_append.1 m with m | m
  · replace m : .used h k y true ∈ opening F v x := by
      rcases claims_cases a with rfl | ⟨_, _, _, rfl, -⟩ <;> simp at m
      exact m
    rcases x with ⟨s, ek, c⟩ | _ | _ | _ | _ <;> simp only [opening, List.mem_singleton, List.not_mem_nil, reduceCtorEq] at m
    obtain ⟨r, j, m⟩ := List.mem_flatMap.1 m
    rcases mem_marks m with ⟨u, -⟩ | ⟨_, w, ⟨u, o, -⟩ | ⟨u, -⟩⟩ <;> cases u
    exact .inr ⟨o, List.mem_map.2 ⟨r, j, by rw [seen, aim_shut w o]⟩⟩
  · refine (List.mem_append.1 m).elim (fun m => ?_) fun m => .inl ⟨e, m, a⟩
    obtain ⟨_, _, _, -, rfl | ⟨_, _, _, _, _, _, -, rfl⟩⟩ := mem_warned m <;> exact a.elim
/-- A new read under a hidden name after the first phase. -/
theorem claimed_late (a : Claimed (added F g x (v, l) ++ l) h k y) : Claimed (early F v l x) h k y ∨
    (∃ s ek r rid handle share n c, x = .key s ek (.keep r rid handle share n) ∧ h = .hk s ∧ k = (v.ring s).hk ∧ y = .coinKey handle c) ∨
    ∃ s share a b, x = .fall s share ∧ h = .hk s ∧ y = .coinKey a b := by
  obtain ⟨e, m, a⟩ := a
  obtain ⟨q, z, w⟩ := news_split F g v x
  rcases claims_cases a with rfl | ⟨s, b, c, rfl, rfl, rfl⟩
  · simp only [added, z, List.map_append, List.append_assoc] at m
    rcases List.mem_append.1 m with m | m
    · rcases mem_noted F m with ⟨_, _, -, u⟩ | ⟨_, _, _, _, _, _, _, -, _, u⟩ | u; exacts [(nomatch u), (nomatch u), absurd rfl (u.2.2 _)]
    rcases List.mem_append.1 m with m | m
    · obtain ⟨_, m, u⟩ := List.mem_map.1 m; cases u; exact .inr (.inr (w _ _ _ m))
    · exact .inl ⟨_, m, a⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨u, _, _, _, _, _, rfl⟩ := kept_added F g (s := (v, l)) m
      exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl, u, rfl⟩)
    · exact .inl ⟨_, List.mem_append_right _ (List.mem_append_right _ m), a⟩
/-- A read of the first phase is under a hidden name, which it claims, or under the name that is shown. -/
theorem raws_cases {r} (m : (r, k, y) ∈ raws F v x) : (∃ h, r = some h ∧ v.Hidden h ∧ Claimed (early F v l x) h k y) ∨ r = v.shown k y := by
  rcases x with ⟨s, ek, c⟩ | _ | _ | _ | _ <;> simp only [raws, List.mem_singleton, List.not_mem_nil] at m
  · obtain ⟨ρ, j, z⟩ := List.mem_map.1 m
    cases z
    by_cases o : ∃ h ∈ v.label s ρ.1, v.Hidden h
    · obtain ⟨h, a, b⟩ := o
      refine .inl ⟨h, aim_shut a b, b, .event (.used h ρ.2.1 ρ.2.2 true), List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨ρ, j, ?_⟩, rfl⟩), rfl, rfl, rfl⟩
      rw [marks_shut a b (firsts_plain F j)]; exact List.mem_singleton_self _
    · exact .inr (aim_open fun h a b => o ⟨h, a, b⟩)
  · cases m; exact .inr rfl
/-- The ledger after a call that keeps a share does not depend on the coin key. -/
theorem added_keep {s ek r rid handle share n} (e : pairs g v s r rid = pairs g' v s r rid) :
    added F g (.key s ek (.keep r rid handle share n)) (v, l) = added F g' (.key s ek (.keep r rid handle share n)) (v, l) ∧
    .kept s (v.ring s).hk handle (record F s.2 share n (pairs g v s r rid)) ∈ added F g (.key s ek (.keep r rid handle share n)) (v, l) := by
  have rec' (p : Party → Key) (c : Key) : record F s.2 share n (update p s.2 c) = record F s.2 share n p :=
    congrArg (fun f => F.hash (.inr (.record share f))) (funext fun j => by by_cases u : j = s.2 <;> simp [u])
  have zero (p : Party → Key) (c : Key) (P : Party → Prop) : (∃ j ≠ s.2, P j ∧ update p s.2 c j = 0) ↔ ∃ j ≠ s.2, P j ∧ p j = 0 :=
    exists_congr fun j => and_congr_right fun u => by rw [update_of_ne u]
  simp only [added, noted, turn, Vault.after, Vault.note, update_self, ringed, news, logged, rec', zero, e, List.cons_append, List.mem_cons, true_or, and_self]
theorem asked_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (r : (z : Z') → Prog Z V (V' z)) (p : Prog Z' V' α) :
    ∀ c ∈ asked g (p.via r), ∃ z ∈ asked (fun z => eval g (r z)) p, c ∈ asked g (r z) := by
  induction p with
  | ret a => exact fun _ m => nomatch m
  | draw q k ih => exact ih _
  | ask z k ih =>
    intro c m
    rcases List.mem_append.1 ((asked_bind g (r z) _ ▸ m :)) with m | m
    · obtain ⟨z', a, b⟩ := ih _ c m; exact ⟨z', List.mem_append_left _ a, b⟩
    · exact ⟨z, List.mem_append_right _ List.mem_cons_self, m⟩
theorem asked_sight (G : (c : Sight N) → c.Ans) (γ) {α : Type} (p : Prog (Raw L kem) Raw.Ans α) :
    ∀ c ∈ asked G (p.via fun ρ => call (R := Sight.Ans) (γ, ρ)), c.2 ∈ asked (fun ρ => G (γ, ρ)) p := fun c m => by
  obtain ⟨z, a, b⟩ := asked_via G _ p c m
  cases List.mem_singleton.1 b; exact a
/-- **The two phases of a call.** -/
theorem code_split (x) (s : State N) : ∃ (β : Type) (p : Prog (Sight N) Sight.Ans β) (q : β → Prog (Sight N) Sight.Ans (x.Reply × State N)),
    code F i x s = p >>= q ∧ NoDraw p ∧ (∀ b, NoDraw (q b)) ∧ (∀ G, ∀ c ∈ asked G p, c.2 ∈ raws F s.v x) ∧ ∀ G G', ∃ G₀,
      eval G' (q (eval G p)) = pass F i G₀ x s ∧ (pass F i G₀ x s).2.l = (pass F i G x s).2.l ∧ ∀ c ∈ asked G' (q (eval G p)),
        ∃ a ek r rid handle share n d, x = .key a ek (.keep r rid handle share n) ∧ c.2 = seen s.v a .hk (s.v.ring a).hk (.coinKey handle d) ∧
          .kept a (s.v.ring a).hk handle d ∈ (pass F i G x s).2.l := by
  by_cases o : ∀ a ek y, x = .key a ek y → ¬ Keeps y
  · refine ⟨_, code F i x s, pure, (bind_pure _).symm, noDraw_code F i x s, fun _ => trivial, fun G c m => ?_,
      fun G _ => ⟨G, eval_code .., rfl, nofun⟩⟩
    rw [code, asked_bind, asked_map] at m
    rcases List.mem_append.1 m with m | m
    · exact asked_plain F _ s.v o ▸ asked_sight G _ _ c m
    · have := asked_sight G _ _ c m
      unfold probe at this
      cases z : probed s.v x <;> rw [z] at this
      · cases this
      · exact List.mem_singleton.1 this ▸ probed_raw F z
  simp only [not_forall, not_not] at o
  obtain ⟨a, ek, y, rfl, o⟩ := o
  rcases y with _ | _ | _ | _ | _ | _ | _ | ⟨r, rid, handle, share, n⟩ <;> try exact o.elim
  obtain ⟨p, np, hp, e⟩ := keep_split F s.v a ek r rid handle share n
  let γ := N.plant (.key a ek (.keep r rid handle share n)) s.v s.γ 0
  have split : code F i (.key a ek (.keep r rid handle share n)) s = p.via (fun ρ => call (γ, ρ)) >>= fun y =>
      (fun c => ((), s.after F i (.key a ek (.keep r rid handle share n)) γ ((), s.v.after c.2 a { s.v.ring a with held := update y.1 a.2 c.1 } (.keep r rid handle share n)))) <$>
        (supply raw a ek (.prf .hk (s.v.ring a).hk (.coinKey handle (record F a.2 share n y.1))) y.2).via fun ρ => call (γ, ρ) := by
    refine (congrArg (fun z => _ <$> Prog.via (fun ρ => call (R := Sight.Ans) (γ, ρ)) z) e).trans ?_
    rw [Common.via_bind]
    exact (_root_.map_bind ..).trans (congrArg _ (funext fun _ => by rw [Common.via_map]; exact Functor.map_map ..))
  have ev (G : (c : Sight N) → c.Ans) : eval G (p.via fun ρ => call (γ, ρ)) = (pairs (fun ρ => G (γ, ρ)) s.v a r rid, more s.v (stored s.v a r rid)) :=
    (eval_via ..).trans (hp _).1
  refine ⟨_, _, _, split, noDraw_via np fun _ => noDraw_call _, fun _ => noDraw_map _ (noDraw_via (noDraw_supply ..) fun _ => noDraw_call _),
    fun G c m => (hp _).2 _ (asked_sight G _ _ c m), fun G G' => ?_⟩
  let G₀ (c : Sight N) : c.Ans := if Coined c.2.2.2 then G' c else G c
  have same : pairs (fun ρ => G₀ (γ, ρ)) s.v a r rid = pairs (fun ρ => G (γ, ρ)) s.v a r rid :=
    funext fun j => by unfold pairs; split; exacts [rfl, if_neg id]
  have led := added_keep F (l := s.l) (ek := ek) (handle := handle) (share := share) (n := n) same
  refine ⟨G₀, ?_, ?_, fun c m => ?_⟩
  · rw [← eval_code, split, eval_bind, ev, ev, same, eval_map, eval_map, eval_via, eval_via, (eval_prf ..).1, (eval_prf ..).1]
    have z (w a k b c) : peek (fun z => eval G₀ (call (γ, z))) w a .hk k (.coinKey b c) = peek (fun z => eval G' (call (γ, z))) w a .hk k (.coinKey b c) :=
      if_pos trivial
    rw [z]
  · rw [pass_l, pass_l]; exact congrArg (· ++ _) led.1
  · rw [asked_map, ev] at m
    have := asked_sight G' _ _ c m
    rw [(eval_prf ..).2, quiet_seen (quiet_stored s.v a r rid)] at this
    refine ⟨a, ek, r, rid, handle, share, n, _, rfl, List.mem_singleton.1 this, ?_⟩
    rw [pass_l]; exact List.mem_append_left _ (added_keep F (g' := fun ρ => G (γ, ρ)) rfl).2
end Graupel.Reshare.Moves.Named
