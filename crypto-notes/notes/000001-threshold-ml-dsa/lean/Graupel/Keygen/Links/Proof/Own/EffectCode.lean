import Graupel.Keygen.Links.Proof.Own.Store
/-! # What the channel code does to the table when a test passes only on a tag that was made -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
open Graupel.Keygen.Links (Broad)
open Graupel.Keygen.Links.Cut (session)
open Apart (leaves_map leaves_mono leaves_bind leaves_all link_same)
variable {G : Setup} {J : Joint G} {F : Face G} {β γ : Type} (ρ : Rules G) (s : Crs G)

/-- The calls of the later game pass on, and the store answers reads and tests. -/
def still : (y : Top F ⊕ Probe (Read G) Key) → Store J → Prog (Top F) (Top.Reply F) (Two (Top.Reply F) (Probe.Ans (Wide.Ans J.engine)) y × Store J)
  | .inl y, v => .ask y fun r => .ret (r, v)
  | .inr y, v => probe y v
def code (x : Op F ⊕ Prim J.engine) (z : Held J.engine × Store J) :
    Prog (Top F) (Top.Reply F) (Two (Op.Ans F) (Prim.Ans J.engine) x × Held J.engine × Store J) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (groundP ρ s (.inl x) z.1).serve still z.2
variable {ρ s}
theorem serve_op (x : Op F) (z : Held J.engine × Store J) : (op x).serve (code ρ s) z =
    (fun r => (r.1, (r.2, z.1.2), z.2)) <$> ofCoins (parties ρ s x z.1.1) := by
  refine (serve_call ..).trans ?_
  simp only [code, groundP, Named.ground, via_map, via_via, serve_map, Functor.map_map]
  rw [Apart.left_serve (g' := call) (fun _ _ => rfl), via_self, Functor.map_map]
theorem look_seq (f : _ → Code F J.engine β) (z : Held J.engine × Store J) : (op .look >>= f).serve (code ρ s) z =
    (f (z.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))).serve (code ρ s) z := by
  rw [serve_seq, serve_op]; rfl
theorem leaves_op {x : Op F} {z : Held J.engine × Store J} {P} (h : Leaves P (ofCoins (parties ρ s x z.1.1))) :
    Leaves (fun r => P (r.1, r.2.1.1) ∧ r.2.1.2 = z.1.2 ∧ r.2.2 = z.2) ((op x).serve (code ρ s) z) := by
  rw [serve_op]; exact leaves_map (leaves_mono h fun _ q => ⟨q, rfl, rfl⟩)

/-- A relation between stores that holds along a run. -/
structure Along (A : Store J → Store J → Prop) : Prop where
  (refl : ∀ v, A v v) (trans : ∀ {a b c}, A a b → A b c → A a c) (grow : ∀ {a b}, A a b → Grow a b)
theorem along_adds (P : TagIn G → Prop) : Along (J := J) (Adds P) := ⟨.refl, .trans, And.left⟩
theorem along_eq : Along (J := J) fun v v' => v' = v := ⟨fun _ => rfl, fun a b => b.trans a, fun e => e ▸ .refl _⟩
variable (ρ s) in
/-- The program keeps the parties and the named keys, moves the store along A, and ends in Q. -/
structure Does (A : Store J → Store J → Prop) (Q : β → Store J → Prop) (p : Code F J.engine β) : Prop where
  run (z) : Leaves (fun r => r.2.1.1 = z.1.1 ∧ r.2.1.2.1.1 = z.1.2.1.1 ∧ A z.2 r.2.2 ∧ Q r.1 r.2.2) (p.serve (code ρ s) z)
variable {A A' : Store J → Store J → Prop} {Q Q' : β → Store J → Prop} {P : TagIn G → Prop} {p q : Code F J.engine β}
theorem Does.mono (h : Does ρ s A Q p) (a : ∀ v v', A v v' → A' v v') (i : ∀ b v, Q b v → Q' b v) : Does ρ s A' Q' p :=
  ⟨fun z => leaves_mono (h.run z) fun _ e => ⟨e.1, e.2.1, a _ _ e.2.2.1, i _ _ e.2.2.2⟩⟩
theorem Does.ite {c : Prop} {_ : Decidable c} (h : c → Does ρ s A Q p) (k : ¬ c → Does ρ s A Q q) : Does ρ s A Q (if c then p else q) := by
  split_ifs with e; exacts [h e, k e]
theorem Does.map {W : γ → Store J → Prop} {f : β → γ} (h : Does ρ s A (fun b => W (f b)) p) : Does ρ s A W (f <$> p) :=
  ⟨fun z => by rw [serve_map]; exact leaves_map (h.run z)⟩
section
variable (o : Along A)
include o
theorem Does.pure {a : β} (h : ∀ v, Q a v) : Does (F := F) ρ s A Q (pure a) := ⟨fun _ => ⟨rfl, rfl, o.refl _, h _⟩⟩
theorem Does.bind {W : γ → Store J → Prop} {W' : β → γ → Store J → Prop} {f : β → Code F J.engine γ} (h : Does ρ s A Q p)
    (k : ∀ a, Does ρ s A (W' a) (f a)) (i : ∀ a v b v', Q a v → Grow v v' → W' a b v' → W b v') : Does ρ s A W (p >>= f) := ⟨fun z => by
  rw [serve_seq]
  exact leaves_bind (h.run z) fun r e => leaves_mono ((k r.1).run r.2) fun _ e' =>
    ⟨e'.1.trans e.1, e'.2.1.trans e.2.1, o.trans e.2.2.1 e'.2.2.1, i _ _ _ _ e.2.2.2 (o.grow e'.2.2.1) e'.2.2.2⟩⟩
theorem Does.mapM {ι : Type} {f : ι → Code F J.engine β} {W : ι → β → Store J → Prop} (m : ∀ y b v v', W y b v → Grow v v' → W y b v')
    (l : List ι) (h : ∀ y ∈ l, Does ρ s A (W y) (f y)) : Does ρ s A (fun u v => List.Forall₂ (W · · v) l u) (l.mapM f) := by
  induction l with
  | nil => exact .pure o fun _ => .nil
  | cons y l ih =>
    rw [List.mapM_cons]
    exact (h y (.head _)).bind o (W' := fun a u v => ∃ t, u = a :: t ∧ List.Forall₂ (W · · v) l t)
      (fun a => (ih fun y q => h y (.tail _ q)).bind o (W' := fun t u _ => u = a :: t) (fun _ => .pure o fun _ => rfl)
        fun t _ _ _ x g e => ⟨t, e, x.imp fun _ _ w => m _ _ _ _ w g⟩)
      fun _ _ _ _ x g ⟨_, e, t⟩ => e ▸ .cons (m _ _ _ _ x g) t
theorem does_toss (x) : Does (F := F) ρ s A (fun _ _ => True) (prim (.toss x)) := ⟨fun z => by
  refine Eq.mpr (congrArg _ (serve_call ..)) ?_
  simp only [code, groundP, Named.ground, via_map, closed_via, serve_map, closed_serve, Functor.map_map]
  exact leaves_map (leaves_all _ fun _ => ⟨rfl, rfl, o.refl _, trivial⟩)⟩
end

/-! ## Streams -/
def readBy (i : Option (Party G)) (y : Handle G × In G) (v : Store J) : Prog (Top F) (Top.Reply F) ((Key × Moulin.Engine.Dealt) × Store J) :=
  (fun r => (r.1.1.1, r.2)) <$> look (side (i, .inl y.2)) v
theorem serve_prim (x : Prim J.engine) (h : (x matches .toss _ | .test ..) = false) (z : Held J.engine × Store J) :
    (prim x : Code F _ _).serve (code ρ s) z = (fun r => (r.1.1, (z.1.1, r.1.2, z.1.2.2), r.2)) <$>
      (primitives x z.1.2.1).serve (readBy x.reader) z.2 := by
  refine (serve_call ..).trans ?_
  cases x <;> cases h <;> simp only [code, groundP, Named.ground, via_map, via_via, serve_map, serve_via, Functor.map_map] <;>
    refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y v => ?_) <;>
    simp only [Prog.bind, Prog.serve, still, probe, readBy, Prog.map_eq, Prog.bind_assoc]
theorem leaves_stream (k : Named J.engine) (i j) (x : In G) (v : Store J) (h : ∀ z, x = .inl z → P z ∧ z.2.1 ≠ z.2.2.1 ∧ z.2.1 = i) :
    Leaves (fun r => Adds P v r.2 ∧ ∀ z, x = .inl z → j ∉ G.C → tagAt r.2 i z = some r.1.1)
      ((stream k i j x).serve (readBy (F := F) (some i)) v) := by
  unfold stream
  split_ifs with c
  · exact ⟨.refl _, fun _ _ n => absurd c n⟩
  rw [serve_call]
  refine leaves_map (leaves_mono (leaves_look (P := P) _ v fun z e => ?_) fun r ⟨a, _, b⟩ => ⟨a, ?_⟩)
  · cases x <;> cases e
    obtain ⟨a, b, rfl⟩ := h z rfl
    exact ⟨a, b, rfl⟩
  · rintro z rfl -
    rw [tagAt, cell_congr a.1.cut, b]; rfl
variable {i j : Party G} {d : Digest G}
theorem does_tag {e x} (n : i ≠ j) (h : P (e, i, j, between i j d, x)) : Does (J := J) (F := F) ρ s (Adds P)
    (fun t v => j ∉ G.C → tagAt v i (e, i, j, between i j d, x) = some t) (prim (.tag e i j d x)) := ⟨fun z => by
  rw [serve_prim _ rfl, primitives, serve_map]
  exact leaves_map (leaves_map (leaves_mono (leaves_stream (P := P) _ i j _ z.2 (by rintro _ ⟨⟩; exact ⟨h, n, rfl⟩))
    fun _ q => ⟨rfl, rfl, q.1, q.2 _ rfl⟩))⟩
theorem does_encrypt (n m) : Does (J := J) (F := F) ρ s (Adds P) (fun _ _ => True) (prim (.encrypt n i j m)) := ⟨fun z => by
  rw [serve_prim _ rfl, primitives, serve_map]
  exact leaves_map (leaves_map (leaves_mono (leaves_stream (P := P) _ i j _ z.2 nofun) fun _ q => ⟨rfl, rfl, q.1, trivial⟩))⟩
theorem does_receive (n m) : Does (J := J) (F := F) ρ s (Adds P) (fun _ _ => True) (prim (.receive n i m)) := ⟨fun z => by
  rw [serve_prim _ rfl, primitives, serve_map]
  refine leaves_map (leaves_map (leaves_mono (P := fun r => Adds P z.2 r.2) ?_ fun _ q => ⟨rfl, rfl, q, trivial⟩))
  generalize z.2 = v
  induction (n.1.old.erase i).sort (· ≤ ·) generalizing v with
  | nil => exact .refl _
  | cons j l ih =>
    rw [List.mapM_cons, serve_seq, serve_map]
    refine leaves_bind (leaves_map (P' := fun r => Adds P v r.2) (leaves_mono (leaves_stream (P := P) _ i j _ v nofun) fun _ q => q.1)) fun r a => ?_
    rw [serve_seq]
    exact leaves_bind (ih r.2) fun _ b => a.trans b⟩
theorem does_test (e x t) : Does (J := J) (F := F) ρ s (Adds P) (fun ok v => ok → j ∉ G.C → let z := (e, j, i, between j i d, x)
    tagAt v i z ≠ none ∧ v.1.read (sideOf i z)) (prim (.test e j i d x t)) := ⟨fun z => by
  refine Eq.mpr (congrArg _ (serve_call ..)) ?_
  simp only [code, groundP, test]
  split_ifs with c
  · exact ⟨rfl, rfl, .refl _, fun _ n => absurd c n⟩
  · exact ⟨rfl, rfl, .of (.mark ..) rfl, fun ok _ => ⟨fun n => (nomatch n.symm.trans ok), mark_read ..⟩⟩⟩

/-! ## Tests, replies and messages -/
/-- Party i found a tag of each honest sender of the echo e. -/
def Found (i : Party G) (e : Echo) (d : Digest G) (v : Store J) : Prop := ∀ j ∈ (e.senders d.1).erase i, j ∉ G.C →
  ∃ x, let z := (e, j, i, between j i d, x); tagAt v i z ≠ none ∧ v.1.read (sideOf i z)
theorem Found.grow {e} {v v' : Store J} (h : Found i e d v) (g : Grow v v') : Found i e d v' := fun j m c =>
  (h j m c).imp fun _ q => ⟨g.tagAt_ne q.1, g.read _ q.2⟩
theorem does_tested (e x tags) : Does (J := J) (F := F) ρ s (Adds P) (fun ok v => ok → Found i e d v) (tested i e d x tags) := by
  refine .map ((Does.mapM (along_adds P) ?_ _ fun j _ => does_test e (x j) (tags j)).mono (fun _ _ => id) fun u v h ok j m c => ⟨x j, ?_⟩)
  · exact fun _ _ _ _ h g ok c => ⟨g.tagAt_ne (h ok c).1, g.read _ (h ok c).2⟩
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 m)
  exact h.get hn (h.length_eq ▸ hn) (ok _ (List.get_mem ..)) c
theorem does_hear (r sum tags e) : Does (J := J) (F := F) ρ s (Adds P) (fun y v => y.isSome → ∀ e' ∈ e, Found i e' d v) (hear i d r sum tags e) := by
  have o := along_adds (J := J) P
  rcases e with _ | e
  · exact .pure o fun _ _ => nofun
  rw [Apart.hear_eq]
  refine (does_tested e r.aux tags).bind o (W' := fun ok y _ => y.isSome → ok) (fun ok => .ite (fun c => ?_) fun _ => .pure o fun _ => nofun) ?_
  · refine Does.bind o (Q := fun _ _ => True) (W' := fun _ _ _ => True) (.ite (fun _ => does_toss o
      (.read (nameOf d, e) (view e d) fun j => (((r.aux j).headD 0 : ℕ) : Piece))) fun _ => .pure o fun _ => trivial) ?_
      fun _ _ _ _ _ _ _ _ => c
    rintro (_ | v)
    exacts [.pure o fun _ => trivial, .map (.ite (fun _ => does_receive ..) fun _ => .pure o fun _ => trivial)]
  · rintro ok v y v' h g k c _ ⟨⟩
    exact (h (k c)).grow g
/-- The tags that a message with the echo o makes, and what the message shows. -/
def Makes (i : Party G) (d : Digest G) (o : Option Echo) (z : TagIn G) : Prop :=
  z.1 ∈ o ∧ ∃ x, z = (z.1, i, z.2.2.1, between i z.2.2.1 d, x) ∧ (z.1 = .final → x = [])
def Shows (i : Party G) (d : Digest G) (o : Option Echo) (u : Message J.engine) (v : Store J) : Prop := (o = none → u.tags = []) ∧ ∀ e ∈ o,
  (u.listed = [] ↔ ¬ (e ≠ .final ∧ i ∈ e.pieces d.1)) ∧ List.Forall₂ (fun j t => j ∉ G.C → tagAt v i (e, i, j, between i j d, u.listed) = some t)
    (((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)) u.tags
theorem does_emit (m : Said G) : Does (J := J) (F := F) ρ s (Adds (Makes i d m.echo)) (Shows i d m.echo) (emit i d m) := by
  obtain ⟨body, _ | e, y⟩ := m
  · exact .pure (along_adds _) fun _ => ⟨fun _ => rfl, nofun⟩
  have o := along_adds (J := J) (Makes i d (some e))
  have rest (x : List ℕ) (hx : x = [] ↔ ¬ (e ≠ .final ∧ i ∈ e.pieces d.1)) : Does (F := F) ρ s (Adds (Makes i d (some e))) (Shows i d (some e))
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= fun tags =>
        (fun z => (⟨body, x, tags, z⟩ : Message J.engine)) <$> if e = .one ∧ i ∈ d.1.old then
          ((d.1.new.erase i).sort (· ≤ ·)).mapM fun j => prim (.encrypt (nameOf d) i j (y j)) else pure []) := by
    refine (Does.mapM o (fun _ _ _ _ h g c => g.tagAt (h c)) _ fun j m => does_tag (ne_of_mem_erase ((mem_sort _).1 m)).symm
      ⟨rfl, x, rfl, fun c => hx.2 fun n => n.1 c⟩).bind o (W' := fun tags u _ => u.listed = x ∧ u.tags = tags) (fun tags => .map (.ite
        (fun _ => (Does.mapM o (W := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) _ fun j _ => does_encrypt (j := j) _ (y j)).mono (fun _ _ => id)
          fun _ _ _ => ⟨rfl, rfl⟩) fun _ => .pure o fun _ => ⟨rfl, rfl⟩)) ?_
    rintro tags v u v' h g ⟨rfl, rfl⟩
    exact ⟨nofun, by rintro _ ⟨⟩; exact ⟨hx, h.imp fun _ _ q c => g.tagAt (q c)⟩⟩
  rw [Apart.emit_eq]
  by_cases c : e ≠ .final ∧ i ∈ e.pieces d.1
  · rw [if_pos c, bind_map_left]
    exact (does_toss o _).bind o (fun _ => rest _ (iff_of_false nofun (not_not.2 c))) fun _ _ _ _ _ _ => id
  · rw [if_neg c]
    exact rest [] (iff_of_true rfl c)
end MoulinUnaided.EngineWire.Probed
