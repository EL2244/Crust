import MoulinMajority.Sealed.OnBytes.ChosenMoves.Vetted.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Main
/-! # Under the rule, each start of a new party is trusted -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Vetted
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem}

/-! ## What a step trusts -/
theorem shape_name {parts : List Bytes} {ρ ρ' t name} (h : shape (G := G) parts ρ ρ' = some (t, name)) : name = parts.getD 5 [] := by
  match parts, h with
  | version :: [kind] :: [K] :: _ :: listed :: name' :: more, h =>
    replace h := (Option.ite_none_right_eq_some.1 h).2
    split at h
    · split at h <;> cases h; rename_i c; exact c.2.1.symm
    · split at h <;> cases h; rfl
    · split at h <;> cases h; rfl
    · split at h <;> cases h; rfl
    · cases h
/-- A start that names the key of its task at a party outside the old ones. -/
def Joins (i : Party G) (z : Bytes × KeyInfo) (o : Command (types G Unit) ⊕ Order G) : Prop :=
  ∃ p t s parts about, o = .inr (.start p t s parts about) ∧ i ∉ t.parties ∧ i ∈ everyone t ∧ keyIn t = some z.2 ∧ z.1 = parts.getD 5 []
theorem give_trusts (i : Party G) (d : Desk G) (p x) : Leaves (fun y => y.1.trusts = none) (d.give i (wire K G) p x) := by
  unfold Desk.give
  split
  · refine Rule.leaves_bind (Rule.leaves_true _) fun r _ => ?_
    split <;> rfl
  · rfl
theorem step_trusts (i : Party G) (d : Desk G) (o) : Leaves (fun y => ∀ z ∈ y.1.trusts, Joins i z o) (d.step i (wire K G) o) := by
  rcases o with c | ⟨p, t, s, parts, about⟩ | _ | ⟨p, x⟩ | ⟨p, y⟩
  · cases c <;> exact nofun
  · rw [Desk.step]
    split
    swap; · exact nofun
    by_cases c : d.procs p = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · rw [if_neg c]; exact nofun
    rw [if_pos c]
    refine Rule.leaves_bind (Rule.leaves_true _) fun b _ => ?_
    cases b
    · exact nofun
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ z m => ?_
    replace m : (if i ∈ t.parties then none else (shape (G := G) parts t.committee (target t)).bind fun x => (keyIn t).map (x.2, ·)) = some z := m
    split_ifs at m with n
    obtain ⟨x, e, u⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨k, v, rfl⟩ := Option.map_eq_some_iff.1 u
    exact ⟨_, _, _, _, _, rfl, n, c.2.2, v, shape_name e⟩
  · exact nofun
  · exact Hop.leaves_imp (give_trusts i d p x) fun y e z m => by rw [e] at m; cases m
  · exact Rule.leaves_bind (Rule.leaves_true _) fun x _ => Rule.leaves_bind (give_trusts i d p x) fun y e z m => by
      replace m : y.1.trusts = some z := m
      rw [e] at m; cases m
theorem start_joins {pk : Party G → Bytes} (i p parts s key joins ρ ρ' about) : Leaves (fun o => ∀ z, Joins i z (.inr o) → joins = true ∧ key = some z.2 ∧ z.1 = parts.getD 5 [])
    (startOn pk K i p parts s key joins ρ ρ' about) := by
  have no (p) (z) : Joins i z (.inr (.copy p p)) → joins = true ∧ key = some z.2 ∧ z.1 = parts.getD 5 [] := fun ⟨_, _, _, _, _, e, _⟩ => by cases e
  have go (t : Task G) (c : Prop) (h : c → ∀ z, Joins i z (.inr (.start p t s parts about)) → joins = true ∧ key = some z.2 ∧ z.1 = parts.getD 5 []) :
      ∀ z, Joins i z (.inr (if c ∧ Takes pk K i t about then .start p t s parts about else .copy p p)) → joins = true ∧ key = some z.2 ∧ z.1 = parts.getD 5 [] := by
    split
    · rename_i v; exact h v.1
    · exact no p
  intro u v
  show Leaves _ (if _ then _ else _)
  split
  swap; · exact no p
  split
  · refine go _ _ fun _ => ?_
    rintro z ⟨_, _, _, _, _, e, -, -, k, -⟩; cases e; cases k
  · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => go _ _ fun _ => ?_
    rintro z ⟨_, _, _, _, _, e, n, m, -⟩; cases e
    exact (n (by simpa [everyone, Task.receivers] using m)).elim
  · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => go _ _ fun c => ?_
    rintro z ⟨_, _, _, _, _, e, n, -, k, u⟩; cases e
    exact ⟨c.2.1.2 n, k, u⟩
  · exact no p
theorem order_joins {pk : Party G → Bytes} (i l) (b : Bid) : Leaves (fun o => ∀ z, Joins i z (.inr o) → z ∈ joining (G := G) (.inr b)) (order pk K i l b) := by
  cases b with
  | copy => rintro z ⟨_, _, _, _, _, e, _⟩; cases e
  | feed p y =>
    cases y with
    | sign => rintro z ⟨_, _, _, _, _, e, _⟩; replace e := Sum.inr.inj e; split_ifs at e <;> cases e
    | _ => rintro z ⟨_, _, _, _, _, e, _⟩; cases e
  | file => rintro u z ⟨_, _, _, _, _, e, _⟩; replace e := Sum.inr.inj e; beta_reduce at e; split_ifs at e <;> cases e
  | «open» p task period seed joins old new =>
    refine Hop.leaves_imp (start_joins _ _ _ _ _ _ _ _ _) fun o h z j => ?_
    obtain ⟨a, b, c⟩ := h z j
    cases joins with
    | none => cases a
    | some key => cases (Option.some.inj b : key = z.2); exact congrArg some (Prod.ext c.symm rfl)
theorem bytes_trusts (i run x v) (s : (onBytes K G).State) : Leaves (fun y => ∀ z ∈ y.1.1.trusts, z ∈ joining x) ((onBytes K G).step i run x v s) := by
  refine leaves_via (Rule.leaves_bind (P := fun o => ∀ z, Joins i z o → z ∈ joining x) ?_ fun o h => ?_) _
  swap
  · refine Rule.leaves_bind (leaves_first _ (leaves_first _ (leaves_via (step_trusts i _ o) _) _) _) fun y u => ?_
    exact fun z m => h z (u z m)
  cases x with
  | inl c => rintro z ⟨_, _, _, _, _, e, _⟩; cases e
  | inr b => exact Rule.leaves_bind (order_joins i _ b) fun _ u => u

/-! ## The two games on one run -/
abbrev plainModel (K : MoulinMajority.Kem) (G : Setup) : Model (onBytes K G) := .static fun c => c.T - 1
theorem passes_on (c : Config (onBytes K G)) (i run x) (h : Vetted c.log x) : (vetting K G).answer (.step i run x) c = (plainModel K G).answer (.step i run x) c := by
  rw [Model.answer, Model.answer]
  exact if_congr (and_congr_right fun _ => and_congr_left fun _ => iff_true_intro h) rfl rfl
theorem stops (c : Config (onBytes K G)) (i run x) (h : ¬ Vetted c.log x) : (vetting K G).answer (.step i run x) c = pure (none, c) := by
  rw [Model.answer]; exact if_neg fun u => h u.2.1
theorem vet_run (A : Threshold.Adversary (onBytes K G) α) (i) : (vet K G α).run A i = (A i).serve (vetMove K) [] >>= fun r => pure r.1 := by
  refine Eq.trans ?_ (show Hop.play (pure (i, [])) (vetMove K) (fun a _ => pure a) A = _ from rfl)
  rw [← aside_alone (vet K G α).ν (Hop.play ..), alone, via_play]; rfl
/-- The list of the layer is that of the log, and each start so far was trusted. -/
structure Held (c : Config (onBytes K G)) (l : List (Bytes × KeyInfo)) : Prop where
  (list : ∀ z, z ∈ l ↔ ∃ j run x y notes, .step j run x y notes ∈ c.log.events ∧ y.stored = some z.2 ∧ y.name = z.1)
  (trust : ∀ a i run x y notes b, c.log.events = a ++ .step i run x y notes :: b → ∀ z ∈ y.trusts, ∃ j run' x' y' notes', .step j run' x' y' notes' ∈ b ∧ y'.stored = some z.2 ∧ y'.name = z.1)
theorem Held.capped {c : Config (onBytes K G)} {l} (h : Held c l) (u : Caps (RealKem.plain (asRead c)).log) : Capped (RealKem.plain (asRead c)).log := by
  refine ⟨u, fun i run p x y notes m => ?_, fun a i run x y notes b e z m => ?_⟩
  · simp only [RealKem.plain, asRead, List.map_map] at m
    obtain ⟨ev, -, q⟩ := List.mem_map.1 m
    rcases ev with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q
  · simp only [RealKem.plain, asRead, List.map_map] at e
    obtain ⟨a', r, e₁, -, e₂⟩ := List.map_eq_append_iff.1 e
    obtain ⟨ev, b', rfl, q, rfl⟩ := List.map_eq_cons_iff.1 e₂
    rcases ev with ⟨_, _, x', _, _⟩ | _ <;> cases q
    obtain ⟨j, r', x'', y', n', m', k⟩ := h.trust _ _ _ _ _ _ _ e₁ z m
    exact ⟨j, r', _, y', n', List.mem_map.2 ⟨_, m', rfl⟩, k⟩
theorem Held.step {c : Config (onBytes K G)} {l} (h : Held c l) (i run x) (v : Vetted c.log x) :
    Leaves (fun r => Held r.2 ((r.1.bind fun z => z.1.stored.map (z.1.name, ·)).toList ++ l)) ((plainModel K G).answer (.step i run x) c) := by
  rw [Model.answer]
  split_ifs
  swap; · exact h
  refine Rule.leaves_bind (Rule.leaves_true _) fun u _ => Rule.leaves_bind (leaves_first _ (bytes_trusts i run x u _) _) fun ⟨⟨y, s⟩, sh⟩ t => ⟨fun z => ?_, fun a j r x' y' n b e z m => ?_⟩
  · show z ∈ (y.1.stored.map (y.1.name, ·)).toList ++ l ↔ ∃ j r x' y' n, _ ∈ Event.step i run x y.1 y.2 :: c.log.events ∧ _
    rw [List.mem_append, h.list]
    refine ⟨fun u => u.elim (fun u => ?_) fun ⟨j, r, x', y', n, m, k⟩ => ⟨j, r, x', y', n, .tail _ m, k⟩, fun ⟨j, r, x', y', n, m, k⟩ => (List.mem_cons.1 m).imp (fun e => ?_) fun m => ⟨j, r, x', y', n, m, k⟩⟩
    · obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 u)
      exact ⟨_, _, _, _, _, .head _, e, rfl⟩
    · cases e; rw [k.1, k.2]; exact .head _
  · replace e : Event.step i run x y.1 y.2 :: c.log.events = _ := e
    cases a with
    | nil => cases e; exact v z (t z m)
    | cons _ a => exact h.trust a j r x' y' n b (List.cons.inj e).2 z m
theorem attain_le (p : α → Config (layered (wire K G)) → Prog (Oracle G) (Oracle.Ans G) β) {P Q : α → Config (layered (wire K G)) → β → Prop}
    (h : ∀ a c b, (Caps c.log → Capped c.log) → P a c b → Q a c b) (A) :
    attain K (fun a g => do pure (P a g (← p a g))) A ≤ reach K (fun a g => do pure (Q a g (← p a g))) ((vet K G α).run A) := by
  have := countable_octet (G := G)
  let both (x : Threshold.Move (onBytes K G)) (u : List (Bytes × KeyInfo) × Config (onBytes K G)) := (fun r => (r.1.1, r.1.2, r.2)) <$> (vetMove K x u.1).serve (plainModel K G).answer u.2
  have e (win : Goal (onBytes K G) α) : (vetting K G).adv (.random (Octet.law G)) G.corrupt win A =
      (Game.on (Octet.law G) (begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) (vetting K G).answer fun a g => (fun b => decide b) <$> win a g).chance A := by
    rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind]
  have e' (win : Goal (onBytes K G) α) : (plainModel K G).adv (.random (Octet.law G)) G.corrupt win ((vet K G α).run A) =
      (Game.on (Octet.law G) ((fun y => (y.1, [], y.2)) <$> begun (onBytes K G) G.corrupt <$> (onBytes K G).setup) both fun a u => (fun b => decide b) <$> win a u.2).chance A := by
    rw [Model.adv, Env.Pr, Env.law_random, game_play, chance_on, ← lazy_decide]
    simp only [Hop.play, _root_.map_bind, vet_run, bind_map_left, Common.serve_seq, serve_serve_pair, LawfulMonad.bind_assoc]
    rfl
  rw [attain, reach, e, e']
  refine on_le _ (fun _ c u => c = u.2 ∧ Held c u.1) (fun g F F' h => ?_) (fun g x c ⟨l, c'⟩ F F' ⟨u, s⟩ h => ?_) (fun g f c ⟨l, c'⟩ ⟨u, s⟩ => ?_) A
  · generalize (onBytes K G).setup = q
    rw [Functor.map_map, Sessions.mean_map, Sessions.mean_map]
    refine avg_le_avg fun y _ => h _ _ ([], (begun (onBytes K G) G.corrupt y).2) ⟨rfl, fun z => ⟨fun m => (List.not_mem_nil m).elim, fun ⟨_, _, _, _, _, m, _⟩ => ?_⟩, fun a i run x y' n b e => ?_⟩
    · simp at m
    have : Event.step i run x y' n ∈ (begun (onBytes K G) G.corrupt y).2.log.events := by erw [e]; simp
    simp [begun] at this
  · dsimp only at u s; subst u
    have same (k : Leaves (fun r => Held r.2 l) ((plainModel K G).answer x c)) :
        avg (fixed g ((plainModel K G).answer x c)) F ≤ avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((plainModel K G).answer x c >>= fun r => pure ((r.1, l), r.2)))) F' := by
      rw [Sessions.mean_map, Sessions.mean_bind]
      exact avg_le_avg fun r m => (h _ _ (_, _) ⟨rfl, leaves_at k r m⟩).trans_eq (avg_pure ((r.1, l), r.2) fun a => F' (a.1.1, a.1.2, a.2)).symm
    cases x with
    | oracle z => refine same (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_); exact s
    | corrupt i => refine same ?_; rw [Model.answer, if_neg fun u => u.1]; exact s
    | ideal b j => 
      refine same ?_
      rw [Model.answer]; split_ifs; exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ⟨s.1, s.2⟩, s]
    | step i run x =>
      have iff : (∀ z ∈ joining x, z ∈ l) ↔ Vetted c.log x := forall₂_congr fun z _ => s.list z
      by_cases v : Vetted c.log x
      · rw [passes_on c i run x v]
        show _ ≤ avg (fixed g (_ <$> (vetMove K (.step i run x) l).serve _ c)) F'
        rw [vetMove, if_pos (iff.2 v)]
        show _ ≤ avg (fixed g (_ <$> ((plainModel K G).answer (.step i run x) c >>= _))) F'
        rw [Sessions.mean_map, Sessions.mean_bind]
        exact avg_le_avg fun r m => (h _ _ (_, _) ⟨rfl, leaves_at (s.step i run x v) r m⟩).trans_eq
          (avg_pure ((r.1, (r.1.bind fun z => z.1.stored.map (z.1.name, ·)).toList ++ l), r.2) fun a => F' (a.1.1, a.1.2, a.2)).symm
      · rw [stops c i run x v]
        show _ ≤ avg (fixed g (_ <$> (vetMove K (.step i run x) l).serve _ c)) F'
        rw [vetMove, if_neg (mt iff.1 v)]
        exact (avg_pure ..).trans_le ((h _ _ (_, _) ⟨rfl, s⟩).trans_eq (avg_pure ..).symm)
  · dsimp only at u s; subst u
    simp only [Common.via_bind, Common.via_pure, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun v => v.imp_left (h _ _ _ s.capped))
theorem passes : Passes := fun G K =>
  ⟨fun A => ⟨attain_le (fun (f : Claim) g => (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2)
      (fun _ _ _ s v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, s v.2.2.2.2⟩) A,
    attain_le (fun (f : Claim) g => (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) (fun _ _ _ s v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, s v.2.2.2.2⟩) A⟩,
    attain_le found fun _ _ _ s v => ⟨v.1, v.2.1, s v.2.2⟩⟩

/-! ## Counts -/
theorem serve_calls {c : Threshold.Move (onBytes K G) → Bool} (p : Prog (Threshold.Move (onBytes K G)) Threshold.Move.Reply β) :
    ∀ l n, Law.Calls c p n → Law.Calls c (p.serve (vetMove K) l >>= fun r => pure r.1) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun l n u b m => ih b l n (u b m)
  | ask x k ih =>
    intro l n u
    cases x with
    | step i run x =>
      show Law.Calls c ((vetMove K (.step i run x) l >>= _) >>= _) n
      rw [vetMove]; split_ifs
      exacts [⟨u.1, fun r => ih r _ _ (u.2 r)⟩, Law.calls_mono (ih none l _ (u.2 none)) (Nat.sub_le ..)]
    | _ => exact ⟨u.1, fun r => ih r _ _ (u.2 r)⟩
theorem keeps : Keeps := fun G K α => by
  refine ⟨fun x s u => ?_, fun n M S A => ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h i => ?_⟩⟩
  · cases x with
    | oracle z => exact ⟨.ask (.inl (.oracle z)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases u
  all_goals rw [vet_run]
  exacts [serve_calls _ _ _ (h.1 i), serve_calls _ _ _ (h.2 i), serve_calls _ _ _ (h i)]
theorem vet_gains {M} {A : Threshold.Adversary (onBytes K G) α} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hb : v.Back Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : v.Bounds Threshold.Move.isOracle ((vet K G α).run A) ∧ v.Back Threshold.Move.isOracle ((vet K G α).run A) := by
  have pr : (vet K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle id := fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  have own : (vet K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A 0 :=
    (owns _ _ _ _ _ _ _ _ _ _ _ A M hM).2.1 (fun _ _ => 0) _ ⟨fun _ => le_rfl, fun x s m u => by
      cases x with
      | oracle => exact (u rfl).elim
      | step i run x =>
        have e := vetMove.eq_1 K s i run x
        show Law.Spends _ (Prog.via _ (vetMove K (.step i run x) s)) _ _
        erw [e]; split_ifs
        exacts [⟨le_rfl, fun _ => le_rfl⟩, le_rfl]
      | _ => exact ⟨le_rfl, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩
  have e : v.under id 0 = v := by cases v; simp [Gains.under]
  exact ⟨e ▸ (tools.passes _ _ _ _ _ _ _ _ (vet K G α) _ _ _ pr).1 ⟨[]⟩ A v _ own hv, e ▸ Hop.back.1 _ _ _ _ _ _ _ _ (vet K G α) _ _ _ A v _ pr ⟨[]⟩ own hb⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Vetted
