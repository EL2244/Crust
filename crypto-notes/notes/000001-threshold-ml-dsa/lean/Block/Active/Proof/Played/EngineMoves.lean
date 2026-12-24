import Block.Active.Proof.Played.EngineTables
/-! # Paths through the channel code of the whole network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinUnaided.Played
open MoulinBlock.Engine.Witness.Enter (Hops landed tagged sentOf crew)
open Witness (coins_bind entryFor view')
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β γ : Type}

/-- The setting of a path. -/
structure Way (F : Face G) (Γ : Suite G) where
  (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
  (g : Handle G × (Input G Piece Piece ⊕ PadInput G) → (Γ.Tag × Dealt) × Pad) (ok : Handle G → Prop)
variable (W : Way F Γ)
/-- The program can end in `a` with no entry into the later game. -/
def Ln (p : Lines F Γ β) (a : β) : Prop := ∀ y log, Walk (top W.g W.ok y) p log a log
def N₀ : Named Γ := fun _ _ _ => default
def Mids (p : Mid F β) (a : β) : Prop := Ln W ((ofCoins p).via fun y => .ask (.inl y) .ret) a
def Go (p : Code F Γ β) (h : Parties G) (u : Tab Γ) (a : β) (h' : Parties G) (u' : Tab Γ) : Prop :=
  Ln W ((p.via fun y => .ask (.inl y) .ret).serve (ground W.ρ W.s) (h, (N₀, u.1), u.2)) (a, h', (N₀, u'.1), u'.2)
def St (p : Streams Γ β) (a : β) : Prop := Walk (fun y (_ : Unit) r _ => W.ok y.1 ∧ r = (W.g (y.1, .inl (Γ.hashed y.2))).1) p () a ()
def ends : Input G (Digest G) (Name G) → Party G × Party G | .inl (_, i, j, _) => (i, j) | .inr (_, i, j) => (i, j)
/-- The stream on the path. -/
def fl (y : Input G (Digest G) (Name G)) : Γ.Tag × Dealt :=
  if (ends y).1 ∈ G.C ∨ (ends y).2 ∈ G.C then known y else (W.g (handle y, .inl (Γ.hashed y))).1
variable {W} {h h' h'' : Parties G} {u u' u'' : Tab Γ}
theorem Ln.bind {p : Lines F Γ β} {f : β → Lines F Γ γ} {a b} (r : Ln W p a) (r' : Ln W (f a) b) : Ln W (p >>= f) b :=
  fun y log => (r y log).bind (r' y log)
theorem Ln.map {p : Lines F Γ β} (f : β → γ) {a} (r : Ln W p a) : Ln W (f <$> p) (f a) := fun y log => (r y log).map f
theorem Mids.bind {p : Mid F β} {f : β → Mid F γ} {a b} (r : Mids W p a) (r' : Mids W (f a) b) : Mids W (p >>= f) b := by
  unfold Mids; rw [coins_bind, via_bind]; exact Ln.bind r r'
theorem Mids.pure (a : β) : Mids W (pure a) a := fun _ _ => .ret _ _
theorem mids_advance {p : PartyProg G β} {r} (m : Hops p r) : Mids W (advance false p) r := fun y log => by
  induction m with
  | ret a => exact .ret _ _
  | coin i _ ih => exact .draw i (PMF.mem_support_uniformOfFintype i) ih
  | draw x hx _ ih => exact .ask x log ⟨hx, rfl⟩ ih
  | fly m k => exact .ret _ _
theorem mids_settle {s l c a} {p : Steps G (Kept G)} {r} (m : Hops p.run r) (hr : r ≠ .inl none) : ∃ y,
    y.1 = (sentOf r).body ∧ Mids W (World.settle (real W.ρ s) ⟨l, [], [], []⟩ c a p) (some y, ⟨l.set c (landed a r), tagged a r, [], []⟩) := by
  have ha : Mids W (advance (decide a.Leads && (real (F := F) W.ρ s).exact c) p.run) r := by
    rw [show (real (F := F) W.ρ s).exact c = false from rfl, Bool.and_false]; exact mids_advance m
  rcases r with (_ | kept) | ⟨m, k⟩
  · exact (hr rfl).elim
  · refine ⟨({}, 0), rfl, ha.bind ?_⟩
    dsimp only
    rw [if_neg (show ¬ (real (F := F) W.ρ s).stops a kept from id)]
    exact .pure _
  · exact ⟨_, rfl, ha.bind (by simpa only [List.append_nil, tagged, landed] using Mids.pure _)⟩
theorem Go.pure (a : β) : Go W (pure a) h u a h u := fun _ _ => .ret _ _
theorem Go.bind {p : Code F Γ β} {f : β → Code F Γ γ} {a b} (g : Go W p h u a h' u') (g' : Go W (f a) h' u' b h'' u'') :
    Go W (p >>= f) h u b h'' u'' := by unfold Go; rw [via_bind, serve_seq]; exact Ln.bind g g'
theorem Go.map {p : Code F Γ β} (f : β → γ) {a} (g : Go W p h u a h' u') : Go W (f <$> p) h u (f a) h' u' := g.bind (.pure _)
theorem Go.mapM {ι : Type} {f : ι → Code F Γ β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, Go W (f x) h u (v x) h u) →
    Go W (l.mapM f) h u (l.map v) h u
  | [], _ => .pure _
  | x :: l, g => by
    rw [List.mapM_cons]
    exact (g x (by simp)).bind ((Go.mapM l fun y m => g y (by simp [m])).bind (.pure _))
theorem Go.ite {c : Prop} [Decidable c] {p q : Code F Γ β} {f : β → Code F Γ γ} {a b}
    (g : Go W (if c then p else q) h u a h' u') (g' : Go W (f a) h' u' b h'' u'') :
    Go W (if c then p >>= f else q >>= f) h u b h'' u'' := by split_ifs at g ⊢ <;> exact g.bind g'
theorem go_op {x : Op F} {a} (g : Mids W (parties W.ρ W.s x h) (a, h')) : Go W (op (Γ := Γ) x) h u a h' u :=
  Ln.bind (a := (a, h', (N₀, u.1), u.2)) (Ln.map (fun r : x.Ans × Parties G => (r.1, r.2, (N₀ (Γ := Γ), u.1), u.2)) g) fun _ _ => .ret _ _
theorem St.lift {p : Streams Γ β} {a} (g : St W p a) :
    Ln W (p.via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1) a := fun y log => by
  obtain ⟨_, m, rfl⟩ := Walk.sim (h' := fun x s r s' => Walk (top W.g W.ok y) (.ask (.inr (x.1, .inl (Γ.hashed x.2))) fun r => .ret r.1) s r s')
    (I := fun _ l => l = log) (fun x _ r _ l e m => ⟨l, .ask _ l ⟨m.1, rfl, rfl⟩ (m.2 ▸ .ret _ _), e⟩) g log rfl
  exact m.via
theorem go_prim {x : Prim Γ} {a} (g : St W (primitives x (N₀, u.1)) (a, N₀, u.1)) (hx : ∀ z, ground (F := F) W.ρ W.s (.inl (.inr x)) z =
      (fun r => (r.1, z.1, r.2, z.2.2)) <$> (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 := by
      intro; rfl) : Go W (prim x) h u a h u :=
  Ln.bind (p := ground W.ρ W.s (.inl (.inr x)) _) (a := (a, h, (N₀, u.1), u.2)) (by rw [hx]; exact g.lift.map _) fun _ _ => .ret _ _
theorem go_toss {x : Tosses.Call Γ.plan} {a} (m : Tz x u a u') : Go W (prim (.toss x)) h u a h u' :=
  Ln.bind (p := ground W.ρ W.s (.inl (.inr (.toss x))) _) (a := (a, h, (N₀, u'.1), u'.2))
    (fun _ log => (tables_serve m log).map fun r => (r.1.1, h, (N₀, r.1.2), r.2)) fun _ _ => .ret _ _
theorem go_look : Go W (op (Γ := Γ) .look) h u (view' h) h u := go_op (.pure _)
theorem st_stream {i j y} (hi : i ∉ G.C) (he : ends y = (i, j) ∨ ends y = (j, i)) (ho : j ∉ G.C → W.ok (handle y)) :
    St W (stream N₀ i j y) (fl W y) := by
  unfold stream fl
  by_cases c : j ∈ G.C
  · rw [if_pos c, if_pos (by rcases he with e | e <;> simp [e, c])]; exact .ret _ _
  · rw [if_neg c, if_neg (by rcases he with e | e <;> simp [e, c, hi])]; exact .call ⟨ho c, rfl⟩

/-! ## Messages -/
/-- The echo that the party sends. -/
def outEcho (t : Task G) (j : Party G) : Stop G → Option Echo | .inl _ => some .final | .inr (m, _) => m.echo.filter (j ∈ ·.senders t)
variable (W) in
/-- What party `j` sends at the digest `d`, with the listed entry `x`. -/
def expected (d : Digest G) (j : Party G) (r : Stop G) (x : List ℕ) : Message Γ := match outEcho d.1 j r with
  | none => ⟨(sentOf r).body, x, [], []⟩
  | some e => ⟨(sentOf r).body, x, (((d.1.old ∪ d.1.new).erase j).sort (· ≤ ·)).map fun i => (fl W (.inl (e, j, i, between j i d, x))).1,
      if e = .one ∧ j ∈ d.1.old then ((d.1.new.erase j).sort (· ≤ ·)).map fun i : Party G =>
        (sentOf r).dealing i + (fl W (.inr (nameOf d, j, i))).2 else []⟩
theorem speak_eq {j} {d : Digest G} (hj : j ∈ G.C) (ho : j ∈ d.1.old ∪ d.1.new) (r : Stop G) :
    ∃ x, (outEcho d.1 j r = some .final → x = []) ∧ speak j d r = expected W d j r x := by
  have a (e i d x) : fl W (.inl (e, j, i, d, x)) = known (.inl (e, j, i, d, x)) := if_pos (.inl hj)
  have b (s i) : fl W (.inr (s, j, i)) = known (.inr (s, j, i)) := if_pos (.inl hj)
  rcases r with o | ⟨m, k⟩
  · exact ⟨[], fun _ => rfl, by simp [speak, expected, outEcho, sentOf, a, Option.filter, show j ∈ Echo.final.senders d.1 from ho]⟩
  · rcases e : m.echo.filter (j ∈ ·.senders d.1) with _ | e'
    · exact ⟨[], fun _ => rfl, by simp only [speak, expected, outEcho, sentOf, e, Sum.elim_inr]⟩
    · exact ⟨if e' ≠ .final ∧ j ∈ e'.pieces d.1 then [0] else [], fun c => if_neg fun q => q.1 (Option.some.inj (e.symm.trans c)),
        by simp only [speak, expected, outEcho, sentOf, e, a, b, Sum.elim_inr]⟩
variable (W) in
/-- The streams of honest pairs on this digest may be read. -/
def Fine (d : Digest G) : Prop :=
  ∀ i ∈ (d.1.old ∪ d.1.new) \ G.C, ∀ j ∈ (d.1.old ∪ d.1.new) \ G.C, i ≠ j → W.ok (keyOf (nameOf d) i j, min i j, max i j)
/-- The commitments that the digest lists are 0. -/
def Zero (d : Digest G) : Prop := ∀ j k, (d.2.getLast?.elim [] (·.aux j)).getD k 0 = 0
variable {P : Name G × Echo → Coins G × Coin → Prop} {d : Digest G} {i : Party G}
theorem name_bare (d : Digest G) : nameOf (d.1, d.2.map bare) = nameOf d := by
  simp only [nameOf, List.getLast?_map]; cases d.2.getLast? <;> rfl
theorem near_last (t : Task G) : ∀ l : List (Common G), (nearAll t l).getLast? = l.getLast?.map (·.near t 0)
  | [] | [_] => rfl
  | _ :: r :: l => by rw [nearAll, nearAll, List.getLast?_cons_cons, List.getLast?_cons_cons, ← near_last t (r :: l), nearAll]
theorem name_near (d : Digest G) : nameOf d.near = nameOf d := by
  unfold Digest.near; split; swap; · rfl
  simp only [nameOf, near_last]; cases d.2.getLast? <;> rfl
theorem Zero.view (z : Zero d) (e) : Zero (view e d) := fun j k => by
  unfold EngineWire.view Digest.near; split_ifs; swap; · exact z j k
  split; swap; · exact z j k
  have := z j k
  rw [near_last]; revert this; cases d.2.getLast? with
  | none => exact id
  | some r => intro h; show List.getD (ite ..) k 0 = 0; split_ifs; exacts [h, rfl]
theorem Fine.tag (f : Fine W d) {i j} (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C) (hj : j ∈ (d.1.old ∪ d.1.new) \ G.C) (ne : i ≠ j) (e x) :
    W.ok (handle (.inl (e, i, j, between i j d, x))) := by
  rw [handle, between]; split_ifs
  exacts [name_bare d ▸ f i hi j hj ne, name_near d ▸ f i hi j hj ne]
theorem sender_mem {t : Task G} {e : Echo} {j} (hj : j ∈ e.senders t) : j ∈ t.old ∪ t.new := by
  cases e <;> first | exact hj | exact mem_union_left _ hj | exact mem_union_right _ hj
theorem go_tested {e x tags} (f : Fine W d) (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C)
    (ht : ∀ j ∈ (e.senders d.1).erase i, tags j = (fl W (.inl (e, j, i, between j i d, x j))).1) :
    Go W (tested i e d x tags) h u True h u := by
  have := (Go.mapM (W := W) (h := h) (u := u) (f := fun j => prim (.test e j i d (x j) (tags j))) (v := fun _ => True)
    (((e.senders d.1).erase i).sort (· ≤ ·)) fun j hj => go_prim <| by
      have hj := (mem_sort _).1 hj
      have := (st_stream (W := W) (y := .inl (e, j, i, between j i d, x j)) (mem_sdiff.1 hi).2 (.inr rfl) fun c =>
        f.tag (mem_sdiff.2 ⟨sender_mem (mem_of_mem_erase hj), c⟩) hi (ne_of_mem_erase hj) e _).map (·.1 = tags j, N₀ (Γ := Γ), u.1)
      rwa [show ((fl W (.inl (e, j, i, between j i d, x j))).1 = tags j) = True from eq_true (ht j hj).symm] at this).map (∀ ok ∈ ·, ok)
  rwa [show (∀ ok ∈ List.map (fun _ => True) _, ok) = True from eq_true (by simp)] at this
theorem go_emit (hz : Flat u P) (f : Fine W d) (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C) {r : Stop G} {y}
    (hy : ∀ j, outEcho d.1 i r = some .one → y j = (sentOf r).dealing (some j)) : ∃ x, (outEcho d.1 i r = some .final → x = []) ∧
    Go W (emit i d ⟨(sentOf r).body, outEcho d.1 i r, y⟩) h u (expected W d i r x) h u := by
  unfold emit expected
  rcases e : outEcho d.1 i r with _ | e'
  · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨x, hx, g⟩ : ∃ x, (e' = .final → x = []) ∧ Go W (if e' ≠ .final ∧ i ∈ e'.pieces d.1 then
      ([ZMod.val ·]) <$> prim (.toss (.reveal (nameOf d, e') i (view e' d))) else pure []) h u x h u := by
    split_ifs with q
    · obtain ⟨o, m⟩ := hz.reveal (nameOf d, e') i (view e' d)
      exact ⟨_, fun c => absurd c q.1, (go_toss m).map _⟩
    · exact ⟨[], fun _ => rfl, .pure _⟩
  obtain ⟨ho, hc⟩ := mem_sdiff.1 hi
  refine ⟨x, fun c => hx (Option.some.inj c), Go.ite g (Go.bind (Go.mapM (v := fun j => (fl W (.inl (e', i, j, between i j d, x))).1) _ fun j hj =>
    go_prim ((st_stream (W := W) (y := .inl (e', i, j, between i j d, x)) hc (.inl rfl) fun c => ?_).map fun y : Γ.Tag × Dealt => (y.1, N₀ (Γ := Γ), u.1))) (Go.ite ?_ (.pure _)))⟩
  · have hj := mem_erase.1 ((mem_sort _).1 hj)
    exact f.tag hi (mem_sdiff.2 ⟨hj.2, c⟩) hj.1.symm _ _
  by_cases q : e' = .one ∧ i ∈ d.1.old
  · rw [if_pos q, if_pos q]
    refine Go.mapM _ fun j hj => go_prim ?_
    have hj := mem_erase.1 ((mem_sort _).1 hj)
    rw [← hy j (q.1 ▸ e)]
    exact (st_stream (y := .inr (nameOf d, i, j)) hc (.inl rfl) fun c => f i hi j (mem_sdiff.2 ⟨mem_union_right _ hj.2, c⟩) hj.1.symm).map (y j + ·.2, N₀, u.1)
  · rw [if_neg q, if_neg q]; exact .pure _
theorem go_hear (hz : Flat u P) (f : Fine W d) (hi : i ∈ (d.1.old ∪ d.1.new) \ G.C) {r : Common G} {tags sum e}
    (m : Party G → Dealt) (v) (ht : ∀ e' ∈ e, ∀ j ∈ (e'.senders d.1).erase i, tags j = (fl W (.inl (e', j, i, between j i d, r.aux j))).1)
    (hs : e = some .one → i ∈ d.1.new → sum = ∑ j ∈ d.1.old.erase i, (m j + (fl W (.inr (nameOf d, j, i))).2))
    (hl : Zero d) (hv : ∀ e' ∈ e, (∀ v', P (nameOf d, e') v' → v' = v) ∧ P (nameOf d, e') v) :
    ∃ v' y u', (e ≠ none → e = some .four ∨ i ∈ d.1.old → v'.1 = v) ∧ (e = some .two → d.1.to.isSome → v'.2 = 0) ∧
      (e = some .one → i ∈ d.1.new → y = ∑ j ∈ d.1.old.erase i, m j) ∧ Flat u' P ∧ Go W (hear i d r sum tags e) h u (some (v', y)) h u' := by
  rcases e with _ | e
  · exact ⟨_, _, u, fun c => absurd rfl c, nofun, nofun, hz, .pure _⟩
  obtain ⟨v', u', e1, e2, hz', g⟩ : ∃ v' u', (some e = some .four ∨ i ∈ d.1.old → v'.1 = v) ∧ (e = .two → d.1.to.isSome → v'.2 = 0) ∧ Flat u' P ∧
      Go W (if e = .four ∨ i ∈ d.1.old then readToss e d r else pure (some .none)) h u (some v') h u' := by
    split_ifs with q
    · obtain ⟨w, u', m1, hw, hz'⟩ := hz.read (nameOf d, e) (view e d) (fun j => (((r.aux j).headD 0 : ℕ) : Piece))
        (fun j _ => (congrArg Nat.cast (hl.view e j _)).trans Nat.cast_zero) v (hv e rfl).1 (hv e rfl).2
      exact ⟨(v, w), u', fun _ => rfl, fun c q => hw ⟨c, q⟩, hz', go_toss m1⟩
    · exact ⟨.none, u, fun c => (q (c.imp_left Option.some.inj)).elim, fun _ _ => rfl, hz, .pure _⟩
  obtain ⟨ho, hc⟩ := mem_sdiff.1 hi
  refine ⟨v', if e = .one ∧ i ∈ d.1.new then ∑ j ∈ d.1.old.erase i, m j else 0, u', fun _ => e1, fun c => e2 (Option.some.inj c),
    fun c q => if_pos ⟨Option.some.inj c, q⟩, hz', Go.bind (go_tested f hi (ht e rfl)) ?_⟩
  rw [if_pos trivial]
  refine Go.ite g (Go.ite ?_ (.pure _))
  by_cases q : e = .one ∧ i ∈ d.1.new
  · rw [if_pos q, if_pos q]
    refine go_prim ?_
    have e1 := hs (q.1 ▸ rfl) q.2
    have := (Walk.mapM (f := fun j => (·.2) <$> stream (N₀ (Γ := Γ)) i j (.inr (nameOf d, j, i)))
      (v := fun j => (fl W (.inr (nameOf d, j, i))).2) ((d.1.old.erase i).sort (· ≤ ·)) fun j hj => by
        have hj := mem_erase.1 ((mem_sort _).1 hj)
        exact (st_stream (W := W) (y := .inr (nameOf d, j, i)) hc (.inr rfl) fun c => f j (mem_sdiff.2 ⟨mem_union_left _ hj.2, c⟩) i hi hj.1).map _).map
        fun l => (sum - l.sum, N₀ (Γ := Γ), u'.1)
    rwa [e1, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset, sum_add_distrib, add_sub_cancel_right, ← sum_add_distrib, ← e1] at this
  · rw [if_neg q, if_neg q]; exact .pure _
end MoulinBlock.EngineWire.Played
