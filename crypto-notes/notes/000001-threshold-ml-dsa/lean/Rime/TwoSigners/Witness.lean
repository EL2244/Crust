import Rime.BoundSessions.Witness.All
import Rime.TwoSigners.Proof
/-! # Rime for two signers in one round trip: witnesses -/
noncomputable section
namespace Rime.TwoSigners
open Classical Finset Function Shared.Games Common
/-- At a signer set {i, j}, let r hold the two replies to Reveal. With bound sessions, the second request of the schedule is
a Sign request on the same process and handle. At both members it has the openings that the coordinator forms by taking
off the listed gates, and at j it has the tag that j addressed to i. Without bound sessions it has the two openings as
they came. -/
def Forms : Prop := ∀ (ρ : Row) (W : World ρ.n) (i j : Fin ρ.n), i ≠ j →
  (∀ (x : Joint ρ W (Seed × B 80)) (r : Fin ρ.n → Seed × (Fin ρ.n → B 80)), x.S.1 = {i, j} → x.near = j →
    x.reply = ((r j).1, (r j).2 i) → ∃ sd t, (bound ρ W).second x (r i) = .request x.m (.sign x.hd sd t) ∧
      (boundFlags ρ W).second x (r i) = .request x.m (.sign x.hd sd t) ∧ t j = ((r j).2 i).take 32 ∧
      ∀ l ∈ x.S.1, sd l = BoundSessions.Masked.gated (r l).1 fun h => if h ∈ x.S.1.erase l then (r h).2 l else 0) ∧
  ∀ (x : Joint ρ W Seed) (r : Fin ρ.n → Seed), x.near = j → x.reply = r j → ∃ sd, (masked ρ W).second x (r i) = .request x.m (.sign x.hd sd) ∧
    (flags ρ W).second x (r i) = .request x.m (.sign x.hd sd) ∧ sd i = r i ∧ sd j = r j
/-- Sign reads the openings at the members of its session alone, and with bound sessions the tags at its co-signers alone. -/
def Members : Prop := ∀ (ρ : Row) (W : World ρ.n) g a hd (sd sd' : Fin ρ.n → Seed),
  (∀ (s : Model.Store ρ W) v c, s.revealed hd = some (v, c) → (∀ j ∈ c.S.1, sd j = sd' j) →
    Model.session g a (.sign hd sd) s = Model.session g a (.sign hd sd') s) ∧
  ∀ (t t' : Fin ρ.n → Key) (s : BoundSessions.Model.Store ρ W) v c, s.revealed hd = some (v, c) → (∀ j ∈ c.S.1, sd j = sd' j) →
    (∀ j ∈ c.S.1.erase a.i, t j = t' j) →
      BoundSessions.Model.session g a (.sign hd sd t) s = BoundSessions.Model.session g a (.sign hd sd' t') s
/-- With bound sessions in two rounds, in the toy worlds of Rime/BoundSessions/Witness/Spec.lean, let both signers i and i' be
honest. A fixed list of moves gets its listed replies with a chance above 0. It ends with the local Reveal of i', the
joint message to i with that reply, which gets both replies, and the local Sign. The proof follows one table of the
oracles, on which the matrix, the key, the nonces, the tags and the gates are 0. No joint message is played in the other
three forms. -/
def Answers : Prop := BoundSessions.Model.Wit.InToyWorlds fun ρ W Φ x =>
  ∀ (S : SignerSet (Model.setting ρ W)) i i', S.1 = {i, i'} → i ≠ i' → i ∉ W.C → i' ∉ W.C →
  ∃ (l : Live.Play ((bound ρ W).Replies Φ.Rep)) (j : Joint ρ W (Seed × B 80)) (a r : Seed × (Fin ρ.n → B 80)) 
    (z z' : Fin ρ.K → Option (Vec 5 Fq)) (m : ℕ) (sd : _) (t : _),
    j.S = S ∧ j.near = i' ∧ m ≠ j.m ∧ j.reply = (r.1, r.2 i) ∧ t i = (a.2 i').take 32 ∧ (∀ k, (z k).isSome ∧ (z' k).isSome) ∧
    [⟨.inr (.inl (.request m (.reveal j.hd S j.cms j.sum j.ctx j.msg))), some r⟩, ⟨.inr (.inr j), some (a, z)⟩,
      ⟨.inr (.inl (.request m (.sign j.hd sd t))), some z'⟩] <:+ l ∧
    0 < (Game.on Φ.ν (BoundSessions.Model.setup.via Φ.text) ((bound ρ W).host (BoundSessions.Model.host x Φ))
      fun r s => pure (decide (r = l ∧ (s.processes[j.m]?).map (·.2.i) = some i ∧ (s.processes[m]?).map (·.2.i) = some i'))).chance fun _ => Live.script l
/-- Each adversary of the game is the unfolding of an adversary under the schedule, so the game under the schedule is won
at least as often, with no more hash calls. No quantum adversary is carried over. -/
def Onto : Prop := ∀ (I O M α : Type) (Rep : O → Type) (R : M → Type) (P : Schedule M R) (A : I → Prog (O ⊕ M) (Two Rep R) α),
  ∃ A' : I → Prog (O ⊕ M ⊕ P.J) (P.Replies Rep) α, P.unfolded A' = A ∧
    ∀ i q, Law.Calls Sum.isLeft (A i) q → Law.Calls Sum.isLeft (A' i) q
/-- The factor 2 in Keeps cannot be dropped: an adversary that sends one joint message unfolds to one with two moves on the
path where the first request gets a reply. This shows no bound on forgery that needs the factor. -/
def Doubles : Prop := ∀ (ρ : Row) (W : World ρ.n) (_ : Joint ρ W Seed), ∃ A : Unit → Prog (Empty ⊕ Model.Move ρ W ⊕ (masked ρ W).J)
  ((masked ρ W).Replies Nothing) Unit, Sends Sum.isLeft A 1 ∧ ¬ Sends Sum.isLeft ((masked ρ W).unfolded A) 1

theorem xor_none (s : Seed) : xor s (B.drop 32 48 (0 : B 80)) = s := funext fun i => Fin.ext (by
  have : B.drop 32 48 (0 : B 80) i = 0 := by unfold B.drop B.slice; split_ifs <;> rfl
  simp [Rime.xor, this])
theorem gated_one {ρ : Row} (s : Seed) (j : Fin ρ.n) (t : Fin ρ.n → B 80) (h : ∀ l ≠ j, t l = 0) :
    BoundSessions.Masked.gated s t = xor s ((t j).drop 32 48) := by
  have a (l : List (Fin ρ.n)) (n : l.Nodup) : l.foldr (fun k s => xor s ((t k).drop 32 48)) s =
      if j ∈ l then xor s ((t j).drop 32 48) else s := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
      rw [List.foldr_cons, ih n2]
      by_cases e : k = j
      · subst e; rw [if_neg n1, if_pos List.mem_cons_self]
      · rw [h k e, xor_none]; simp only [List.mem_cons, Ne.symm e, false_or]
  rw [BoundSessions.Masked.gated, a _ (List.nodup_finRange _), if_pos (List.mem_finRange _)]
theorem forms : Forms := by
  refine fun ρ W i j ne => ⟨fun x r hS hn hr => ⟨_, _, rfl, rfl, by simp only [ungated, hr], fun l hl => ?_⟩,
    fun x r hn hr => ⟨_, rfl, rfl, by simp [Joint.openings, hn, ne], by simp [Joint.openings, hn, hr]⟩⟩
  rw [hS] at hl ⊢
  rcases mem_insert.1 hl with rfl | hl
  · rw [gated_one _ j _ fun h e => if_neg (by simp [e])]
    simp [ungated, Joint.openings, hn, hr, ne]
  · obtain rfl := mem_singleton.1 hl
    rw [gated_one _ i _ fun h e => if_neg (by simp [e])]
    simp [ungated, Joint.openings, hn, hr, ne]
section
open Rime.Live Shared.Games.Lifted.OneH.Live Shared.Games.Roster.Core.Wit
variable {O M σ Z : Type} {Rep : O → Type} {R : M → Type} {V : Z → Type} (P : Schedule M R) {g : (z : Z) → V z}
  {host : (y : O ⊕ M) → σ → Prog Z V (Two Rep R y × σ)}
theorem goes_single {s s'} {l : Play R} (e : Goes g (fun m => host (.inr m)) s l s') :
    Goes g (P.host host) s (l.map fun c => ⟨.inr (.inl c.1), c.2⟩) s' := by
  induction e with
  | nil s => exact .nil s
  | cons m _ ih => exact .cons m ih
theorem goes_joint {s s' j r a r' b} (h : P.got j r = some a) (h' : P.got' j a r' = some b)
    (e : Goes g (fun m => host (.inr m)) s [⟨P.first j, r⟩, ⟨P.second j a, r'⟩] s') :
    Goes g (P.host host) s [⟨.inr (.inr j), some (a, b)⟩] s' := by
  obtain - | ⟨m, - | ⟨m', ⟨⟩⟩⟩ := e
  refine .cons (path_iff.1 (path_bind (path_iff.2 m) ?_)) (.nil _)
  rw [h]
  exact path_map_iff.2 ⟨_, path_iff.2 m', by rw [h']; rfl⟩
theorem goes_split {Q : Type} {S : Q → Type} {k : (x : Q) → σ → Prog Z V (S x × σ)} {s s''} (l l' : Play S) (e : Goes g k s (l ++ l') s'') :
    ∃ s', Goes g k s l s' ∧ Goes g k s' l' s'' := by
  induction l generalizing s with
  | nil => exact ⟨s, .nil s, e⟩
  | cons c l ih => obtain - | ⟨m, e⟩ := e; obtain ⟨s', a, b⟩ := ih e; exact ⟨s', .cons m a, b⟩
open BoundSessions.Model BoundSessions.Model.Wit in
theorem answers : Answers := each_of fun ρ hρ C h few _ Φ g fo x S i i' hS ne ci ci' => by
  have n := members_nodup S; have m := fun i => (mem_members S (i := i)).1
  have hi : i ∈ members S := (mem_members S).2 ⟨by simp [hS], ci⟩
  have hi' : i' ∈ members S := (mem_members S).2 ⟨by simp [hS], ci'⟩
  have ne' : Witness.at' C i ≠ Witness.at' C i' := fun q => ne ((List.idxOf_inj (mem_honest.2 ci)).1 q)
  obtain ⟨K₁, g₁, e₁, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_offer i .empty 0⟩) (fun _ => .empty) [] fun _ _ => rfl
  obtain ⟨K₂, g₂, e₂, -⟩ := go_phase (x := x) _ n (fun i hi => ⟨(m i hi).2, step_commit i hρ 1 (update_self ..) (m i hi).1⟩) K₁ _ e₁
  have r' := step_reveal (s := K₂ (Witness.at' C i')) (f := 0) (S := S) (hds := fun _ => Witness.u 0) i' false 0
    (by rw [e₂ i' hi']; dsimp only; rw [update_self]) (m i' hi').1 rfl
  generalize hk' : (⟨_, _, _⟩ : Store ρ (Witness.W0 C h)) = k' at r'
  have r := step_reveal (s := update K₂ (Witness.at' C i') k' (Witness.at' C i)) (f := 0) (S := S) (hds := fun _ => Witness.u 0) i false 0
    (by rw [update_of_ne ne', e₂ i hi]; dsimp only; rw [update_self]) (m i hi).1 rfl
  generalize hk : (⟨_, _, _⟩ : Store ρ (Witness.W0 C h)) = k at r
  have z := step_sign (s := update (update K₂ (Witness.at' C i') k') (Witness.at' C i) k (Witness.at' C i)) (f := 0) (S := S) (b := false) (cms := 0)
    (hds := fun _ => Witness.u 0) i hρ 0 (by rw [update_self, ← hk]; dsimp only; rw [update_self]) fun _ _ => Rime.Live.take_zero ..
  generalize (⟨_, _, _⟩ : Store ρ (Witness.W0 C h)) = k₂ at z
  have z' := step_sign (s := update (update (update K₂ (Witness.at' C i') k') (Witness.at' C i) k) (Witness.at' C i) k₂ (Witness.at' C i'))
    (f := 0) (S := S) (b := false) (cms := 0) (hds := fun _ => Witness.u 0) i' hρ 0
    (by rw [update_of_ne ne'.symm, update_of_ne ne'.symm, update_self, ← hk']; dsimp only; rw [update_self]) fun _ _ => Rime.Live.take_zero ..
  have g₃ := go_act (x := x) (L := (members S).reverse.flatMap (commits 0 1 S).notes ++ ((members S).reverse.flatMap (offers 0).notes ++ []))
    ci' r' (go_act ci r (go_act ci z (go_act ci' z' (.nil _))))
  have all := (face_goes hρ fo ((g₁.append g₂).append g₃)).1
  rw [← List.append_assoc] at all
  have pr : ∀ K L, ((now (h := h) K L).processes[Witness.at' C i]?).map (·.2.i) = some i ∧ ((now (h := h) K L).processes[Witness.at' C i']?).map (·.2.i) = some i' :=
    fun K L => by
      have p : (now (h := h) K L).processes[Witness.at' C i]? = _ := _root_.Rime.BoundSessions.Model.Wit.proc0 (C := C) ci
      have p' : (now (h := h) K L).processes[Witness.at' C i']? = _ := _root_.Rime.BoundSessions.Model.Wit.proc0 (C := C) ci'
      rw [p, p']; exact ⟨rfl, rfl⟩
  obtain ⟨s, a, b⟩ := goes_split _ _ all
  obtain ⟨s₁, b₁, b⟩ := goes_split [_] _ b
  obtain ⟨s₂, b₂, b₃⟩ := goes_split [_, _] [_] b
  let j : Joint ρ (Witness.W0 C h) (Seed × B 80) := ⟨Witness.at' C i, Witness.u 0, S, 0, 0, [], Sign.msgOf false, i', 0⟩
  have u : ungated j (0, 0) = (0, 0) := by
    refine Prod.ext (funext fun l => ?_) (funext fun l => take_tag l)
    simp only [ungated, Joint.openings, j, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, xor_none, update_apply, ite_self]
  have c := (goes_single (bound ρ _) (host := BoundSessions.Model.host x Φ) a).append
    ((goes_single (bound ρ _) (host := BoundSessions.Model.host x Φ) b₁).append ((goes_joint (bound ρ _)
    (host := BoundSessions.Model.host x Φ) (j := j) (r := some (0, 0)) (a := ((0, 0) : Seed × (Fin ρ.n → B 80))) (r' := some fun _ => some 0) rfl rfl (by
      have e (p : (Fin ρ.n → Seed) × (Fin ρ.n → Key)) (q : p = (0, 0)) : Goes g (fun m => BoundSessions.Model.host x Φ (.inr m)) s₁
          [⟨.request j.m (.reveal j.hd j.S j.cms j.sum j.ctx j.msg), some (0, 0)⟩, ⟨.request j.m (.sign j.hd p.1 p.2), some fun _ => some 0⟩] s₂ := by
        subst q; exact b₂
      exact e _ u)).append (goes_single (bound ρ _) (host := BoundSessions.Model.host x Φ) b₃)))
  exact ⟨_, j, (0, 0), (0, 0), fun _ => some 0, fun _ => some 0, Witness.at' C i', 0, 0, rfl, rfl, ne'.symm, rfl, (take_tag i').symm, fun _ => ⟨rfl, rfl⟩,
    List.suffix_append _ _, chance_pos fo.support ⟨_, _, fo.first _ first_path, path_iff.2 c.mem, decide_eq_true ⟨rfl, pr _ _⟩⟩⟩
end
theorem onto : Onto := fun _ O M _ Rep R P A => by
  refine ⟨fun i => (A i).via fun | .inl o => call (Sum.inl o) | .inr m => call (Sum.inr (Sum.inl m)), funext fun i => ?_, fun i => ?_⟩
  · unfold Schedule.unfolded
    dsimp only
    induction A i with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask y k ih => cases y <;> exact congrArg _ (funext ih)
  · dsimp only
    induction A i with
    | ret a => exact fun _ _ => trivial
    | draw p k ih => exact fun q h b hb => ih b q (h b hb)
    | ask y k ih => cases y <;> exact fun q h => ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem members : Members := fun ρ W g a hd sd sd' => ⟨fun s v c h e => by
    have : (fun j => if j ∈ c.S.1 then Masked.H (ρ := ρ) (W := W) (.commit g.gid j (sd j)) else pure (c.commits j, 0)) =
        fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd' j)) else pure (c.commits j, 0) :=
      funext fun j => by split_ifs with m; rw [e j m]; rfl
    simp only [Model.session, h, this], fun t t' s v c h e e' => by
    have : (fun j => if j ∈ c.S.1 then BoundSessions.Masked.H (ρ := ρ) (W := W) (.commit g.gid j (sd j)) else pure (c.commits j, 0)) =
        fun j => if j ∈ c.S.1 then BoundSessions.Masked.H (.commit g.gid j (sd' j)) else pure (c.commits j, 0) :=
      funext fun j => by split_ifs with m; rw [e j m]; rfl
    have k (u : Fin ρ.n → B 80) : (∀ j ∈ c.S.1.erase a.i, t j = (u j).take 32) ↔ ∀ j ∈ c.S.1.erase a.i, t' j = (u j).take 32 :=
      forall_congr' fun j => forall_congr' fun m => by rw [e' j m]
    simp only [BoundSessions.Model.session, BoundSessions.Masked.step, h, this, k]⟩
theorem doubles : Doubles := fun ρ W x => ⟨fun _ => .ask (.inr (.inr x)) fun _ => .ret (), fun _ => ⟨le_rfl, fun _ => trivial⟩,
  fun h => absurd ((h ()).2 (some 0)).1 (by simp)⟩
end Rime.TwoSigners
