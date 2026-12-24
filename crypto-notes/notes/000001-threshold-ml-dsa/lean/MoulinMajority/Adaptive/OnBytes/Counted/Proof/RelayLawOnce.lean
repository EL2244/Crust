import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayLaw
import MoulinMajority.Adaptive.OnBytes.Proof.LinkMachBase
import MoulinMajority.Adaptive.OnBytes.Proof.LinkStepRelayOwners
import MoulinMajority.Adaptive.OnBytes.Witness.Always
/-! # Under the wire and the vault no host falls twice -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Twin
open Classical Function Shared.Games Common Moulin.Proof
open OnBytes.Witness (Only only_one only_mapM FallV FallS fall_no fall_yes lv_fst lv_via)
open OnBytes.Witness.Always (Calm calm_answer)
open Circuits (map_then)
variable {G : Setup} {α β γ : Type} (k : Kit G)

/-- No call lets a host of D fall, and none lets a host fall twice. -/
def Once : List (Party G) → Low G β → Prop
  | _, .ret _ => True | D, .draw _ f => ∀ b, Once D (f b) | D, .ask (.inl _) f => ∀ r, Once D (f r)
  | D, .ask (.inr x) f => (∀ h a b, x = .fall h a b → h ∉ D) ∧ ∀ r, Once (downAfter D x) (f r)
abbrev Stands : StepCall G ⊕ SecretCall G → Prop := Sum.elim (fun _ => True) (¬ FallS ·)
theorem once_bind {D} {f : β → Low G γ} (h : ∀ b, Once D (f b)) : ∀ {q : Low G β}, Only Stands q → Once D (q.bind f)
  | .ret b, _ => h b
  | .draw .., u => fun b => once_bind h (u b)
  | .ask (.inl _) _, u => fun r => once_bind h (u.2 r)
  | .ask (.inr x) _, u => ⟨fun _ _ _ e => by subst e; exact (u.1 trivial).elim, fun r => by
      rw [show downAfter D x = D by cases x <;> first | rfl | exact (u.1 trivial).elim]; exact once_bind h (u.2 r)⟩
theorem vault_stands (ideal : Bool) (x : Vault G) (u : ¬ FallV x) : Only Stands (x.answer ideal) := by
  have sf (y : SecretCall G) (u : ¬ FallS y := by exact id) : Only Stands (safely y) := only_one u
  have up (y : StepCall G) : Only Stands (bare y) := only_one trivial
  have two {α β γ : Type} {p : Low G α} {q : Low G β} (f : α → β → γ) (a : Only Stands p) (b : Only Stands q) : Only Stands (f <$> p <*> q) :=
    Only.bind (f := fun g : β → γ => g <$> q) (fun _ => b.map _) (a.map _)
  have arc (l : Link G) (o i j) : Only Stands (l.streamsFor o i j) := by
    unfold Link.streamsFor
    refine Only.bind (fun _ => by exact trivial) (only_mapM (fun u => two _ ?_ ?_) _)
    all_goals dsimp only; split_ifs; exacts [sf _, sf _, trivial]
  have seeds (l : Link G) (L d) : Only Stands (l.discloseSeeds ideal L d) := .map _ (only_mapM (fun _ => by exact sf _) _)
  have wide (x e r p d) : Only Stands (wideStep (G := G) ideal x e r p d) := by
    cases ideal
    · exact ⟨id, fun _ => up _⟩
    · refine ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ?_⟩⟩⟩
      show Only _ (ite ..)
      split_ifs
      exacts [trivial, .map _ (sf _)]
  cases x with
  | fall => exact (u trivial).elim
  | count | look => exact .map _ (up _)
  | ora | start | sign => exact up _
  | sec y free => exact sf y (by cases y <;> first | exact id | cases free)
  | audit l b => exact seeds ..
  | abort l =>
    show Only _ (match l.runBelow with | .inl e => _ | _ => _)
    rcases l.runBelow with e | e
    · refine ⟨trivial, fun y => ?_⟩
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact two _ (seeds ..) (.map _ (only_mapM (fun _ => by exact sf _) _))
    · trivial
  | step l r p =>
    show Only _ (l.runBelow.elim _ _)
    rcases l.runBelow with e | e
    · refine Only.bind (fun _ => ?_) (only_mapM (fun j => two _ (arc ..) (arc ..)) _)
      dsimp only
      split
      all_goals
        refine Only.bind (fun _ => ?_) ?_
        · cases l.wide
          exacts [up _, wide ..]
        · first | exact only_mapM (fun _ => by exact sf _) _ | exact trivial
    · exact up _
theorem once_calm {ideal D F} {f : β × Wires G → Prog (Vault G) Vault.Reply γ} (h : ∀ r, r.2.fallen = F → Once D ((f r).via (Vault.answer ideal))) :
    ∀ {p : Prog (Vault G) Vault.Reply (β × Wires G)}, Calm F p → Once D ((p.bind f).via (Vault.answer ideal))
  | .ret r, u => h r u
  | .draw .., u => fun b => once_calm h (u b)
  | .ask x _, u => once_bind (fun r => once_calm h (u.2 r)) (vault_stands ideal x u.1)
theorem once_wire (ideal : Bool) (p : Prog (ByteMove G) ByteMove.Reply α) : ∀ (w : Wires G) D, (∀ h ∈ D, h ∈ w.fallen) →
    Once D ((Prod.fst <$> p.serve (Wires.answer k) w).via (Vault.answer ideal)) := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q f ih => exact fun w D h b => ih b w D h
  | ask x f ih =>
    intro w D u
    rw [Prog.serve, show ∀ (p : Prog (Vault G) Vault.Reply _) g, Prod.fst <$> p.bind g = p.bind fun r => Prod.fst <$> (g r : Prog _ _ (α × Wires G)) from
      fun _ _ => Law.bind_assoc ..]
    by_cases e : ∃ h, x = .fall h
    · obtain ⟨h, rfl⟩ := e
      by_cases c : k.host h = h ∧ h ∉ w.fallen ∧ G.Bears (w.fallen ∪ k.places h)
      · rw [Wires.answer, fall_yes k w h c]
        show Once D (Prog.bind (Prog.bind _ _) _)
        rw [Law.bind_assoc]
        refine once_bind (fun P => ?_) (only_mapM (fun j => .map _ (only_one trivial)) _)
        refine ⟨fun _ _ _ e m => ?_, fun r => ih _ _ _ fun j m => ?_⟩
        · cases e; exact c.2.1 (u _ m)
        · refine Finset.mem_union.2 ((List.mem_append.1 m).imp (u j) fun m => ?_)
          rw [List.mem_singleton.1 m]; simpa [Kit.places] using c.1
      · rw [Wires.answer, fall_no k w h c]; exact ih _ w D u
    · exact once_calm (fun r q => ih r.1 r.2 D (q ▸ u)) (calm_answer k x (fun h q => e ⟨h, q⟩) w)
/-- The wire and the vault let each host fall at most once. -/
theorem once_run (ideal : Bool) (A : ByteAdversary G α) (pk) : Once [] ((vault ideal (Party G → Bytes) α).run ((wire k α).run A) pk) := by
  rw [Linking.Mch.vault_run, Linking.Mch.wire_run]
  exact once_wire k ideal _ _ _ nofun
theorem stored_down (x : SecretCall G) (s m) : Leaves (fun r => r.2.1.down = downAfter s.down x) (Stored.answer k x (s, m)) := by
  by_cases e : ∃ f, x = .ask f
  · obtain ⟨f, rfl⟩ := e
    exact Hop.leaves_map _ fun _ => rfl
  · rw [answer_eq k e]
    exact Leaves.bind (lv_fst _ (answer_adds k _ x) m) fun _ p => Hop.leaves_map _ fun _ => p.2
theorem once_serve (p : Low G α) : ∀ s m o, Once s.down p →
    p.serve (Stored.relay k α).host ((s, m), o) = p.serve (Stored.guarded k α).host ((s, m), o) := by
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw q f ih => exact fun s m o h => congrArg _ (funext fun b => ih b s m o (h b))
  | ask x f ih =>
    intro s m o h
    rcases x with x | x <;> dsimp only [Prog.serve] <;> rw [map_then, map_then]
    · exact congrArg _ (funext fun r => ih r.1 s m r.2 (h r.1))
    · rw [show Stored.once k x (s, m) = Stored.answer k x (s, m) by cases x <;> first | rfl | exact if_neg (h.1 _ _ _ rfl)]
      exact Linking.Step.bind_leaves (lv_via _ (stored_down k x s m)) fun r e => ih r.1 r.2.1 r.2.2 o (e ▸ h.2 r.1)
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.onceLaw : Stored.OnceLaw k := fun _ A => .draw _ fun _ _ =>
  .of_eq (congrArg (fun p => Prod.fst <$> (Prog.bind p fun r => .ret r.1).serve _ _) (once_serve k _ _ _ _ (once_run k true A _)))
end MoulinMajority.Adaptive.OnBytes.Code.Twin
