import MoulinUnaided.Carries.Proof.Honest.EnterReply
import MoulinUnaided.Carries.Statement.EngineWhole
import MoulinUnaided.Proof.Played.EngineMoves
/-! # Paths through the channel code of the whole network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open MoulinUnaided.Engine.Witness.Enter (Hops landed tagged sentOf crewC)
open Witness (coins_bind entryFor view')
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β γ : Type}

variable (W : Way F Γ)
def GoC (p : Code F Γ β) (h : Parties G) (u : Tab Γ) (a : β) (h' : Parties G) (u' : Tab Γ) : Prop :=
  Ln W ((p.via fun y => .ask (.inl y) .ret).serve (groundC W.ρ W.s) (h, (N₀, u.1), u.2)) (a, h', (N₀, u'.1), u'.2)
variable {W} {h h' h'' : Parties G} {u u' u'' : Tab Γ}
theorem mids_settleC {s l c a} {p : Steps G (Kept G)} {r} (m : Hops p.run r) (hr : r ≠ .inl none) : ∃ y,
    y.1 = (sentOf r).body ∧ Mids W (World.settle (realC W.ρ s) ⟨l, [], [], []⟩ c a p) (some y, ⟨l.set c (landed a r), tagged a r, [], []⟩) := by
  have ha : Mids W (advance (decide a.Leads && (realC (F := F) W.ρ s).exact c) p.run) r := by
    rw [show (realC (F := F) W.ρ s).exact c = false from rfl, Bool.and_false]; exact mids_advance m
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ⟨({}, 0), rfl, ha.bind ?_⟩
    dsimp only
    rw [if_neg (show ¬ (realC (F := F) W.ρ s).stops a kept from id)]
    exact .pure _
  · exact ⟨_, rfl, ha.bind (by simpa only [List.append_nil, tagged, landed] using Mids.pure _)⟩
theorem GoC.pure (a : β) : GoC W (pure a) h u a h u := fun _ _ => .ret _ _
theorem GoC.bind {p : Code F Γ β} {f : β → Code F Γ γ} {a b} (g : GoC W p h u a h' u') (g' : GoC W (f a) h' u' b h'' u'') :
    GoC W (p >>= f) h u b h'' u'' := by unfold GoC; rw [via_bind, serve_seq]; exact Ln.bind g g'
theorem GoC.map {p : Code F Γ β} (f : β → γ) {a} (g : GoC W p h u a h' u') : GoC W (f <$> p) h u (f a) h' u' := g.bind (.pure _)
theorem GoC.mapM {ι : Type} {f : ι → Code F Γ β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, GoC W (f x) h u (v x) h u) →
    GoC W (l.mapM f) h u (l.map v) h u
  | [], _ => .pure _
  | x :: l, g => by
    rw [List.mapM_cons]
    exact (g x (by simp)).bind ((GoC.mapM l fun y m => g y (by simp [m])).bind (.pure _))
theorem GoC.ite {c : Prop} [Decidable c] {p q : Code F Γ β} {f : β → Code F Γ γ} {a b}
    (g : GoC W (if c then p else q) h u a h' u') (g' : GoC W (f a) h' u' b h'' u'') :
    GoC W (if c then p >>= f else q >>= f) h u b h'' u'' := by split_ifs at g ⊢ <;> exact g.bind g'
theorem go_opC {x : Op F} {a} (g : Mids W (partiesC W.ρ W.s x h) (a, h')) : GoC W (op (Γ := Γ) x) h u a h' u :=
  Ln.bind (a := (a, h', (N₀, u.1), u.2)) (Ln.map (fun r : x.Ans × Parties G => (r.1, r.2, (N₀ (Γ := Γ), u.1), u.2)) g) fun _ _ => .ret _ _
theorem go_primC {x : Prim Γ} {a} (g : St W (primitives x (N₀, u.1)) (a, N₀, u.1)) (hx : ∀ z, groundC (F := F) W.ρ W.s (.inl (.inr x)) z =
      (fun r => (r.1, z.1, r.2, z.2.2)) <$> (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 := by
      intro; rfl) : GoC W (prim x) h u a h u :=
  Ln.bind (p := groundC W.ρ W.s (.inl (.inr x)) _) (a := (a, h, (N₀, u.1), u.2)) (by rw [hx]; exact g.lift.map _) fun _ _ => .ret _ _
theorem go_tossC {x : Tosses.Call Γ.plan} {a} (m : Tz x u a u') : GoC W (prim (.toss x)) h u a h u' :=
  Ln.bind (p := groundC W.ρ W.s (.inl (.inr (.toss x))) _) (a := (a, h, (N₀, u'.1), u'.2))
    (fun _ log => (tables_serve m log).map fun r => (r.1.1, h, (N₀, r.1.2), r.2)) fun _ _ => .ret _ _
theorem go_lookC : GoC W (op (Γ := Γ) .look) h u (view' h) h u := go_opC (.pure _)

/-! ## Messages -/
variable {P : Name G × Echo → Coins G × Coin → Prop} {d : Digest G} {i : Party G}
theorem go_testedC {e x tags} (f : Fine W d) (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C)
    (ht : ∀ j ∈ (e.senders d.1).erase i, tags j = (fl W (.inl (e, j, i, between j i d, x j))).1) :
    GoC W (tested i e d x tags) h u True h u := by
  have := (GoC.mapM (W := W) (h := h) (u := u) (f := fun j => prim (.test e j i d (x j) (tags j))) (v := fun _ => True)
    (((e.senders d.1).erase i).sort (· ≤ ·)) fun j hj => go_primC <| by
      have hj := (mem_sort _).1 hj
      have := (st_stream (W := W) (y := .inl (e, j, i, between j i d, x j)) (mem_sdiff.1 hi).2 (.inr rfl) fun c =>
        f.tag (mem_sdiff.2 ⟨sender_mem (mem_of_mem_erase hj), c⟩) hi (ne_of_mem_erase hj) e _).map (·.1 = tags j, N₀ (Γ := Γ), u.1)
      rwa [show ((fl W (.inl (e, j, i, between j i d, x j))).1 = tags j) = True from eq_true (ht j hj).symm] at this).map (∀ ok ∈ ·, ok)
  rwa [show (∀ ok ∈ List.map (fun _ => True) _, ok) = True from eq_true (by simp)] at this
theorem go_emitC (hz : Flat u P) (f : Fine W d) (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C) {r : Stop G} {y}
    (hy : ∀ j, outEcho d.1 i r = some .one → y j = (sentOf r).dealing (some j)) : ∃ x, (outEcho d.1 i r = some .final → x = []) ∧
    GoC W (emit i d ⟨(sentOf r).body, outEcho d.1 i r, y⟩) h u (expected W d i r x) h u := by
  unfold emit expected
  rcases e : outEcho d.1 i r with _ | e'
  · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨x, hx, g⟩ : ∃ x, (e' = .final → x = []) ∧ GoC W (if e' ≠ .final ∧ i ∈ e'.pieces d.1 then
      ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e') i (view e' d))) else pure []) h u x h u := by
    split_ifs with q
    · obtain ⟨o, m⟩ := hz.reveal (nameOf d, e') i (view e' d)
      exact ⟨_, fun c => absurd c q.1, (go_tossC m).map _⟩
    · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨ho, hc⟩ := mem_sdiff.1 hi
  refine ⟨x, fun c => hx (Option.some.inj c), GoC.ite g (GoC.bind (GoC.mapM (v := fun j => (fl W (.inl (e', i, j, between i j d, x))).1) _ fun j hj =>
    go_primC ((st_stream (W := W) (y := .inl (e', i, j, between i j d, x)) hc (.inl rfl) fun c => ?_).map fun y : Γ.Tag × Dealt => (y.1, N₀ (Γ := Γ), u.1))) (GoC.ite ?_ (.pure _)))⟩
  · have hj := mem_erase.1 ((mem_sort _).1 hj)
    exact f.tag hi (mem_sdiff.2 ⟨hj.2, c⟩) hj.1.symm _ _
  by_cases q : e' = .one ∧ i ∈ d.1.old
  · rw [if_pos q, if_pos q]
    refine GoC.mapM _ fun j hj => go_primC ?_
    have hj := mem_erase.1 ((mem_sort _).1 hj)
    rw [← hy j (q.1 ▸ e)]
    exact (st_stream (y := .inr (nameOf d, i, j)) hc (.inl rfl) fun c => f i hi j (mem_sdiff.2 ⟨mem_union_right _ hj.2, c⟩) hj.1.symm).map (y j + ·.2, N₀, u.1)
  · rw [if_neg q, if_neg q]; exact .pure _
theorem go_hearC (hz : Flat u P) (f : Fine W d) (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C) {r : Common G} {tags sum e}
    (m : Party G → Dealt) (v) (ht : ∀ e' ∈ e, ∀ j ∈ (e'.senders d.1).erase i, tags j = (fl W (.inl (e', j, i, between j i d, r.aux j))).1)
    (hs : e = some .one → i ∈ d.1.new → sum = ∑ j ∈ d.1.old.erase i, (m j + (fl W (.inr (nameOf d, j, i))).2))
    (hl : Zero d) (hv : ∀ e' ∈ e, (∀ v', P (nameOf d, e') v' → v' = v) ∧ P (nameOf d, e') v) :
    ∃ v' y u', (e ≠ none → e = some .four ∨ i ∈ d.1.old → v'.1 = v) ∧ (e = some .two → d.1.to.isSome → v'.2 = 0) ∧
      (e = some .one → i ∈ d.1.new → y = ∑ j ∈ d.1.old.erase i, m j) ∧ Flat u' P ∧ GoC W (hear i d r sum tags e) h u (some (v', y)) h u' := by
  rcases e with _ | e
  · exact ⟨_, _, u, fun c => absurd rfl c, nofun, nofun, hz, .pure _⟩
  obtain ⟨v', u', e1, e2, hz', g⟩ : ∃ v' u', (some e = some .four ∨ i ∈ d.1.old → v'.1 = v) ∧ (e = .two → d.1.to.isSome → v'.2 = 0) ∧ Flat u' P ∧
      GoC W (if e = .four ∨ i ∈ d.1.old then readToss e d r else pure (some .none)) h u (some v') h u' := by
    split_ifs with q
    · obtain ⟨w, u', m1, hw, hz'⟩ := hz.read (nameOf d, e) (view e d) (fun j => (((r.aux j).headD 0 : ℕ) : Piece))
        (fun j _ => (congrArg Nat.cast (hl.view e j _)).trans Nat.cast_zero) v (hv e rfl).1 (hv e rfl).2
      exact ⟨(v, w), u', fun _ => rfl, fun c q => hw ⟨c, q⟩, hz', go_tossC m1⟩
    · exact ⟨.none, u, fun c => (q (c.imp_left Option.some.inj)).elim, fun _ _ => rfl, hz, .pure _⟩
  obtain ⟨ho, hc⟩ := mem_sdiff.1 hi
  refine ⟨v', if e = .one ∧ i ∈ d.1.new then ∑ j ∈ d.1.old.erase i, m j else 0, u', fun _ => e1, fun c => e2 (Option.some.inj c),
    fun c q => if_pos ⟨Option.some.inj c, q⟩, hz', GoC.bind (go_testedC f hi (ht e rfl)) ?_⟩
  rw [if_pos trivial]
  refine GoC.ite g (GoC.ite ?_ (.pure _))
  by_cases q : e = .one ∧ i ∈ d.1.new
  · rw [if_pos q, if_pos q]
    refine go_primC ?_
    have e1 := hs (q.1 ▸ rfl) q.2
    have := (Walk.mapM (f := fun j => (·.2) <$> stream (N₀ (Γ := Γ)) i j (.inr (nameOf d, j, i)))
      (v := fun j => (fl W (.inr (nameOf d, j, i))).2) ((d.1.old.erase i).sort (· ≤ ·)) fun j hj => by
        have hj := mem_erase.1 ((mem_sort _).1 hj)
        exact (st_stream (W := W) (y := .inr (nameOf d, j, i)) hc (.inr rfl) fun c => f j (mem_sdiff.2 ⟨mem_union_left _ hj.2, c⟩) i hi hj.1).map _).map
        fun l => (sum - l.sum, N₀ (Γ := Γ), u'.1)
    rwa [e1, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset, sum_add_distrib, add_sub_cancel_right, ← sum_add_distrib, ← e1] at this
  · rw [if_neg q, if_neg q]; exact .pure _
end MoulinUnaided.EngineWire.Played
