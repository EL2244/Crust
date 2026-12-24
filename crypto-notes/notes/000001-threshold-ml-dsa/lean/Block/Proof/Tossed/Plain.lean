import Block.Proof.Tossed.Defs
import Block.Proof.CheapParty
import Common.Threshold.Proof.Simulate
/-! # A party's steps in the two games -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false

/-- The program makes no call that `bad` marks. -/
def Avoids {Q α : Type} {R : Q → Type} (bad : Q → Bool) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids bad (k b)
  | .ask x k => bad x = false ∧ ∀ r, Avoids bad (k r)
theorem avoids_of_calls {Q α : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} (h : p.Calls c 0) : Avoids c p := by
  induction p with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨by have := h.1; cases e : c x <;> simp_all, fun r => ih r (by simpa using h.2 r)⟩
variable [kit : Kit] {Q : Caps} {C : Finset ℕ} {α : Type}
/-- The calls that read the coins. -/
def odd : (Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => true | _ => false
open Prog.Calls Machine in
theorem step_even (i n : ℕ) (m : Machine) (x) : (m.step i n x).Calls odd 0 := by
  have ha : ∀ z, (odd (.inl (.inl z))).toNat ≤ 0 := fun _ => le_rfl
  have hb : ∀ y, (odd (.inr y)).toNat ≤ 0 := fun _ => le_rfl
  have o := calls_ora ha; have d := calls_act hb
  have f (m : Machine) sid t new : (m.fetch sid t new).Calls odd 0 := ⟨le_rfl, fun _ => trivial⟩
  have k (m : Machine) sid t L : (m.keying i n sid t L).Calls odd 0 := (calls_keying ha hb i n m sid t L).mono (by simp)
  cases x with
  | inl x =>
    simp only [Block.Machine.step]; unfold Block.Machine.start
    split
    · refine bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl
      split; exacts [k _ _ _ _, trivial]
    · trivial
    · refine Prog.Calls.ite (bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl) trivial
      split; exacts [k _ _ _ _, trivial]
    · exact Prog.Calls.ite ⟨le_rfl, fun _ => trivial⟩ trivial
    · rename_i old _ _
      cases m.stored old with
      | none => trivial
      | some y =>
        refine bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl
        split; exacts [calls_batch ha hb i n _ _ _ _ _ _, trivial]
    · exact Prog.Calls.ite (calls_online ha hb i n _ _ _ _ _ _) trivial
    · trivial
    · trivial
  | inr x =>
    simp only [Block.Machine.step]
    split
    · exact k _ _ _ _
    · unfold Block.Machine.join
      split
      · refine (calls_given _ (d _) (Prog.Calls.bind (f _ _ _ _) (b := 0) fun r => ?_)).mono le_rfl
        split
        · exact bind_le (o _) (fun _ => pure _ 0) le_rfl
        · trivial
      · exact (calls_given _ (d _) (Prog.Calls.bind (o _) fun _ => Prog.Calls.ite (pure _ 0) (calls_quiet _ 0))).mono le_rfl
      · trivial
    · exact calls_batch ha hb i n m _ _ _ _ _
    · exact calls_online ha hb i n m _ _ _ _ _
    · exact calls_gather ha n m _ _ _ _ _
    · trivial

/-! ## Logs -/
section
variable {O : Type} {R : O → Type} {S : Scheme τ O R} {w : Log S} {i n : ℕ} {x : Command τ ⊕ S.In} {o : S.Out} {l : List (Note τ)}
theorem corrupt_add : (w.add (.step i n x o l)).Corrupt = w.Corrupt :=
  funext fun _ => propext ⟨fun h => (List.mem_cons.1 h).resolve_left nofun, List.mem_cons_of_mem _⟩
theorem started_add (j m t) : (w.add (.step i n x o l)).Started j m t ↔ (j = i ∧ m = n ∧ x = .inl t) ∨ w.Started j m t :=
  ⟨fun ⟨o', l', h⟩ => (List.mem_cons.1 h).imp (fun e => by cases e; exact ⟨rfl, rfl, rfl⟩) fun h => ⟨o', l', h⟩,
    fun h => h.elim (fun ⟨a, b, c⟩ => ⟨o, l, by subst a b c; exact List.mem_cons_self⟩) fun ⟨o', l', h⟩ => ⟨o', l', List.mem_cons_of_mem _ h⟩⟩
theorem noted_add (j m y) : (w.add (.step i n x o l)).Noted j m y ↔ (j = i ∧ m = n ∧ y ∈ l) ∨ w.Noted j m y :=
  ⟨fun ⟨x', o', l', h, q⟩ => (List.mem_cons.1 h).imp (fun e => by cases e; exact ⟨rfl, rfl, q⟩) fun h => ⟨x', o', l', h, q⟩,
    fun h => h.elim (fun ⟨a, b, c⟩ => ⟨x, o, l, by subst a b; exact List.mem_cons_self, c⟩)
      fun ⟨x', o', l', h, q⟩ => ⟨x', o', l', List.mem_cons_of_mem _ h, q⟩⟩
theorem answer_step {σ : Type} (h : (y : O) → σ → PMF (R y × σ)) (M : Model S) (c : Config S) (u : σ) (coin) (hc : S.coins = .pure coin)
    (ok : ¬ c.log.Corrupt i ∧ M.allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) :
    under h M.answer (.step i n x) (c, u) = (lawWith h ((S.step i n x coin (c.state i)).serve (S.link c.log.Corrupt i) c.shared) u).map
      fun r => (some r.1.1.1, ⟨c.log.add (.step i n x r.1.1.1.1 r.1.1.1.2), update c.state i r.1.1.2, r.1.2⟩, r.2) := by
  rw [under, show M.answer (.step i n x) c = _ from if_pos ok, lawWith_sample_seq, hc, PMF.pure_bind, lawWith_seq, PMF.map_bind,
    ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => (PMF.pure_map ..).trans (by show PMF.pure _ = PMF.pure _; congr!))
theorem answer_refused {σ : Type} (h : (y : O) → σ → PMF (R y × σ)) (M : Model S) (c : Config S) (u : σ)
    (no : ¬ (¬ c.log.Corrupt i ∧ M.allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t))) :
    under h M.answer (.step i n x) (c, u) = .pure (none, c, u) := by
  rw [under, show M.answer (.step i n x) c = _ from if_neg no]; exact PMF.pure_map ..
theorem answer_ideal {σ : Type} (h : (y : O) → σ → PMF (R y × σ)) (M : Model S) (c : Config S) (u : σ) (k y) :
    under h M.answer (.ideal k y) (c, u) = if ∀ i ∈ k, c.log.Corrupt i then
      (lawWith h (S.ideal c.log.Corrupt k y c.shared) u).map fun r => (some r.1.1, { c with shared := r.1.2 }, r.2) else .pure (none, c, u) := by
  split_ifs with ok
  · rw [under, show M.answer (.ideal k y) c = _ from if_pos ok, lawWith_map, PMF.map_comp]; rfl
  · rw [under, show M.answer (.ideal k y) c = _ from if_neg ok]; exact PMF.pure_map ..
end

/-! ## The hosts below -/
def ro : (z : Oracle) → Tab Oracle.Answer → PMF (z.Answer × Tab Oracle.Answer) := (Env.random Oracle.law).answer
variable (C) in
/-- The ideal toss beside the random oracles. -/
def both : (x : Hashes C) → Tab Oracle.Answer × Tosses.State (plan C) → PMF (Hashes.Ans C x × Tab Oracle.Answer × Tosses.State (plan C))
  | .inl x, u => (Tosses.host false x u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (ro z u.1).map fun r => (r.1, r.2, u.2)
theorem lift_law (p : Prog Oracle Oracle.Answer α) (T z) :
    lawWith (both C) (lift C p) (T, z) = (lawWith ro p T).map fun r => (r.1, r.2, z) := by
  induction p generalizing T with
  | ret a => symm; exact PMF.pure_map ..
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show ((ro x T).map _).bind _ = ((ro x T).bind _).map _
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-! ## The resources with another list of coins -/
def up (l : Coins) (sh : (scheme Q).Shared) : (scheme Q).Shared := (({ sh.1.1 with coins := l }, sh.1.2), sh.2)
def Even : (scheme Q).Ask → Prop | .inl (.name ..) | .inl (.coin _) => False | _ => True
variable {bad : ℕ → Prop} {c : Option ℕ} {y : (scheme Q).Ask} {l : Coins} {L : Ledger} {i : ℕ}
theorem ideal_up (h : Even y) (sh) : (scheme Q).ideal bad c y (up l sh) = (fun r => (r.1, up l r.2)) <$> (scheme Q).ideal bad c y sh := by
  obtain ⟨⟨b, s⟩, B⟩ := sh
  rcases y with (_ | ⟨sid, t, new⟩ | sid | _) | y | y
  · exact h.elim
  · cases c with
    | none => rfl
    | some i =>
      simp only [up, Prep.answer, show ({ b with coins := l } : Prep).may = b.may from rfl]
      cases b.may bad i sid t new with
      | none => rfl
      | some N => simp only [Option.elim_some, _root_.map_bind, map_pure]; rfl
  · simp only [up, Prep.answer]; split_ifs <;> rfl
  · exact h.elim
  · cases c with
    | none => rfl
    | some i => simp only [up]; split_ifs <;> rfl
  · rfl
/-- The coins stay, and the joined sessions grow. -/
def Stays (sh sh' : (scheme Q).Shared) : Prop := sh'.1.1.coins = sh.1.1.coins ∧ sh.1.1.joined ⊆ sh'.1.1.joined
theorem ideal_stays (h : Even y) (sh) : Leaves (fun r => Stays sh r.2) ((scheme Q).ideal bad c y sh) := by
  obtain ⟨⟨b, s⟩, B⟩ := sh
  rcases y with (_ | ⟨sid, t, new⟩ | sid | _) | y | y
  · exact h.elim
  · cases c with
    | none => exact ⟨rfl, subset_rfl⟩
    | some i =>
      refine Leaves.map _ ?_
      simp only [Prep.answer]
      cases b.may bad i sid t new with
      | none => exact ⟨rfl, subset_rfl⟩
      | some N => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun ⟨_, _⟩ _ => ⟨rfl, subset_rfl⟩
  · refine Leaves.map _ ?_
    simp only [Prep.answer]
    split_ifs
    exacts [⟨rfl, Set.subset_insert _ _⟩, ⟨rfl, subset_rfl⟩]
  · exact h.elim
  · cases c with
    | none => exact ⟨rfl, subset_rfl⟩
    | some i => dsimp only; split_ifs <;> exact ⟨rfl, subset_rfl⟩
  · exact ⟨rfl, subset_rfl⟩
theorem ideal_lift (h : Even y) (sh) : (tossed Q C).ideal bad c (.inl y) (sh, L) =
    (fun r => (r.1, r.2, L)) <$> lift C ((scheme Q).ideal bad c y sh) := by
  rcases y with (_ | _ | _ | _) | y | y <;> first | rfl | exact h.elim
theorem ideal_law (h : Even y) (sh T z) : lawWith (both C) ((tossed Q C).ideal bad c (.inl y) (up l sh, L)) (T, z) =
    (lawWith ro ((scheme Q).ideal bad c y sh) T).map fun r => ((r.1.1, up l r.1.2, L), r.2, z) := by
  rw [ideal_lift h, ideal_up h, lawWith_map, lift_law, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl

/-! ## A plain step -/
section
variable {f : (y : Oracle ⊕ (scheme Q).Ask) → Prog (Hashes C ⊕ (tossed Q C).Ask) (Two (Hashes.Ans C) (tossed Q C).Ans) (Two Oracle.Answer (scheme Q).Ans y)}
  (f₁ : ∀ z, f (.inl z) = .ask (.inl (.inr z)) .ret) (f₂ : ∀ y, f (.inr y) = .ask (.inr (.inl y)) .ret)
include f₁ f₂ in
theorem step_law {p : Party α} (hp : Avoids odd p) (sh T z) :
    lawWith (both C) (((p.via (protocol Q).route).via f).serve ((tossed Q C).link bad i) (up l sh, L)) (T, z) =
      (lawWith ro ((p.via (protocol Q).route).serve ((scheme Q).link bad i) sh) T).map fun r => ((r.1.1, up l r.1.2, L), r.2, z) := by
  induction p generalizing sh T with
  | ret a => symm; exact PMF.pure_map ..
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b (hp b) sh T)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    have one (w : (scheme Q).Ask) (h : Even w) (k : (scheme Q).Ans w → Prog (Oracle ⊕ (scheme Q).Ask) (Two Oracle.Answer (scheme Q).Ans) α)
        (ih : ∀ r sh T, lawWith (both C) (((k r).via f).serve ((tossed Q C).link bad i) (up l sh, L)) (T, z) =
          (lawWith ro ((k r).serve ((scheme Q).link bad i) sh) T).map fun r => ((r.1.1, up l r.1.2, L), r.2, z)) :
        lawWith (both C) (((Prog.ask (.inr w) k).via f).serve ((tossed Q C).link bad i) (up l sh, L)) (T, z) =
          (lawWith ro ((Prog.ask (.inr w) k).serve ((scheme Q).link bad i) sh) T).map fun r => ((r.1.1, up l r.1.2, L), r.2, z) := by
      rw [Prog.via, f₂]
      show lawWith _ (((tossed Q C).ideal bad (some i) (.inl w) (up l sh, L)).bind _) _ =
        (lawWith ro (((scheme Q).ideal bad (some i) w sh).bind _) T).map _
      rw [lawWith_bind, lawWith_bind, ideal_law h, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
    rcases y with (x | y) | y
    · show lawWith _ (((Prog.ask (.inl x) fun r => (k r).via (protocol Q).route).via f).serve _ _) _ = _
      rw [Prog.via, f₁]
      show ((ro x T).map _).bind _ = ((ro x T).bind _).map _
      rw [PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (hp.2 _) sh r.2)
    · exact one (.inl y) (by cases y <;> first | trivial | cases hp.1) _ fun r => ih r (hp.2 r)
    · exact one (.inr (.inl y)) trivial _ fun r => ih r (hp.2 r)
end
theorem step_stays {p : Party α} (hp : Avoids odd p) (sh) :
    Leaves (fun r => Stays sh r.2) ((p.via (protocol Q).route).serve ((scheme Q).link bad i) sh) := by
  induction p generalizing sh with
  | ret a => exact ⟨rfl, subset_rfl⟩
  | draw d k ih => exact fun b => ih b (hp b) sh
  | ask y k ih =>
    have more {sh sh' : (scheme Q).Shared} (h : Stays sh sh') {q : Prog Oracle Oracle.Answer (α × _)} (h' : Leaves (fun r => Stays sh' r.2) q) :
        Leaves (fun r => Stays sh r.2) q := h'.mono fun _ e => ⟨e.1.trans h.1, h.2.trans e.2⟩
    rcases y with (x | y) | y
    · exact fun r => ih r (hp.2 r) sh
    · exact Leaves.bind (ideal_stays (y := .inl y) (by cases y <;> first | trivial | cases hp.1) sh) fun r e => more e (ih r.1 (hp.2 _) r.2)
    · exact Leaves.bind (ideal_stays (y := .inr (.inl y)) trivial sh) fun r e => more e (ih r.1 (hp.2 _) r.2)
/-- A party that notes its token has joined. -/
theorem step_joins (hon : ¬ bad i) (n m sid old sh) : Leaves (fun r => .token () ∈ r.1.1.2 → sid ∈ r.2.1.1.joined)
    (((scheme Q).step i n (.inl (.other (.coin sid old))) () m).serve ((scheme Q).link bad i) sh) := by
  show Leaves _ ((Prog.via _ (if _ then _ else _)).serve _ _)
  split_ifs
  · obtain ⟨⟨b, s⟩, B⟩ := sh
    show _ → sid ∈ (if ∃ j ∈ some i, ¬ bad j then b.join sid else b).joined
    rw [if_pos ⟨i, rfl, hon⟩]; exact fun _ => Set.mem_insert ..
  · exact nofun

/-! ## A step of a toss -/
section
variable {f : (y : TCall C) → Prog (Hashes C ⊕ (tossed Q C).Ask) (Two (Hashes.Ans C) (tossed Q C).Ans) (TAns C y)}
  (f₁ : ∀ z, f (.inl z) = .ask (.inl (.inl z)) .ret) (f₂ : ∀ y, f (.inr y) = .ask (.inr (.inr y)) .ret)
include f₁ f₂ in
theorem toss_law (hon : ¬ bad i) (p : Prog (TCall C) (TAns C) α) (sh : (scheme Q).Shared) (T) (K : Ledger × Coins) (z) :
    lawWith (both C) ((p.via f).serve ((tossed Q C).link bad i) (up K.2 sh, K.1)) (T, z) =
      (lawWith (plain Q C i) p (K, z)).map fun r => ((r.1, up r.2.1.2 sh, r.2.1.1), T, r.2.2) := by
  induction p generalizing K z with
  | ret a => symm; exact PMF.pure_map ..
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b K z)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    rcases y with x | y
    · rw [Prog.via, f₁]
      show ((Tosses.host false x z).map _).bind _ = (((Tosses.host false x z).map _).bind _).map _
      rw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 K r.2)
    · rw [Prog.via, f₂]
      have e : (tossed Q C).ideal bad (some i) (.inr y) (up K.2 sh, K.1) =
          pure ((keep Q C i y K).1, up (keep Q C i y K).2.2 sh, (keep Q C i y K).2.1) :=
        congrArg pure (if_neg fun h => hon (h i rfl))
      show lawWith _ (((tossed Q C).ideal bad (some i) (.inr y) (up K.2 sh, K.1)).bind _) _ = ((PMF.pure _).bind _).map _
      rw [e, PMF.pure_bind]
      exact ih _ (keep Q C i y K).2 z
end
/-- The configuration with another state of the preprocessing. -/
def setPrep (g : Config (scheme Q)) (b : Prep) : Config (scheme Q) := { g with shared := ((b, g.shared.1.2), g.shared.2) }
theorem coin_law (sid : ℕ) (g : Config (scheme Q)) (T) :
    (under ro (model Q).answer (.ideal none (.inl (.coin sid))) (g, T)).map (fun r => (r.1.join.getD (Classical.arbitrary _), r.2)) =
      (drawn Q sid g.shared.1.1).map fun v => (v.1, setPrep g v.2, T) := by
  obtain ⟨w, st, ⟨b, s⟩, B⟩ := g
  rw [answer_ideal, if_pos (by simp)]
  simp only [Prep.answer, drawn]
  split_ifs
  · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [map_pure, lawWith_pure, PMF.pure_map]; rfl
theorem tossing_law (x : TCall C) (u : Kept C) (g : Config (scheme Q)) (T) :
    lawWith (under ro (model Q).answer) (tossing Q C i x u) (g, T) =
      (trusting Q C i x (u, g.shared.1.1)).map fun r => ((r.1, r.2.1), setPrep g r.2.2, T) := by
  obtain ⟨K, z⟩ := u
  have plain (x) : lawWith (under ro (model Q).answer) ((fun r => (r.1, K, r.2)) <$> sample (Tosses.host false x z) : Trusted Q _) (g, T) =
      ((Tosses.host false x z).map fun r => (r.1, (K, r.2), g.shared.1.1)).map fun r => ((r.1, r.2.1), setPrep g r.2.2, T) := by
    rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  rcases x with (x | _ | ⟨s, j, k⟩ | _) | y
  · exact plain _
  · exact plain _
  · simp only [tossing, trusting]
    rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
    · exact plain _
    · dsimp only
      rw [lawWith_call_seq, PMF.map_bind]
      have := congrArg (PMF.bind · fun v : kit.Pub × Config (scheme Q) × Tab Oracle.Answer =>
        (Tosses.opening s j k c v.1 () z).map fun r => ((r.1, K, r.2), v.2)) (coin_law s.1 g T)
      simp only [lawWith_map, lawWith_sample, PMF.map_comp, comp_def]
      exact (PMF.bind_map ..).symm.trans (this.trans (PMF.bind_map ..))
    · exact plain _
  · exact plain _
  · symm; exact PMF.pure_map ..
theorem trusting_law (p : Prog (TCall C) (TAns C) α) (u : Kept C) (g : Config (scheme Q)) (T) :
    lawWith (under ro (model Q).answer) (p.serve (tossing Q C i) u) (g, T) =
      (lawWith (trusting Q C i) p (u, g.shared.1.1)).map fun r => ((r.1, r.2.1), setPrep g r.2.2, T) := by
  induction p generalizing u g with
  | ret a => symm; exact PMF.pure_map ..
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b u g)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    show lawWith _ ((tossing Q C i y u).bind _) _ = ((trusting Q C i y _).bind _).map _
    rw [lawWith_bind, tossing_law, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2.1 (setPrep g r.2.2))
end Block.Tossed
