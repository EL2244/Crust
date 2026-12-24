import Refine.GyreHelpedBatch.Witness.PlayRounds
/-! # A batch of one group passes on the crate's helpers -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {key : Keys c} {α β : Type}
open _root_.GyreHelped.Engine.Witness (Desk signCrew)

variable {ω : Table c.p lock} {rid : Rid c.p} {pk : Rho × Vec 6 Fq} {sg : Fin c.N → Run c.p → Option (Holder c)}
  {g : F11} {s : Rec c} {n : ℕ} {k : Book c} {D : Desk c.p c.k} {P : ℕ} {j : Fin c.M} {pts : List Fq}
abbrev shape (rid : Rid c.p) (D : Desk c.p c.k) := (skel c rid.task).run D.V
def passed (rid : Rid c.p) (D : Desk c.p c.k) (P : ℕ) (j : Fin c.M) (pts : List Fq) : Entry c :=
  { ent rid D P j pts with y := { (ent rid D P j pts).y with stage := .passed } }
def z32 : Bytes := List.replicate 32 0
theorem mac_zero (e : Entry c) (i a t) : e.y.mac zero (e.part key 0) i a t = z32 := List.ofFn_const 32 0
theorem Nice.one {κ S γ} {x : Plan κ S γ} {m P} (h : Nice x m P) (hm : m ≠ 2) (h1 : ∀ t f, x ≠ .coin t f) (h2 : ∀ f, x ≠ .take f) :
    Nice x 1 P := by
  cases x <;> first | exact ⟨by decide, h.2⟩ | exact h | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _) | exact (by decide : 1 ≠ 2)
theorem delivery {len : Fin c.M → ℕ} {v : Fin c.M → List Fq} [Wide] (h : ∀ a, (v a).length = len a) (small : ∀ a, len a ≤ 2 ^ 21) :
    readDelivery len (routed v fun _ => z32) = some (v, fun _ => z32) ∧ Small (routed v fun _ => z32) := by
  refine ⟨GyreHelpedBatch.Witness.read_routed (fun a => ⟨h a, rfl⟩) fun a => (small a).trans_lt (by decide), ?_⟩
  have := GyreHelpedBatch.Witness.flatten_le (n := 2 ^ 23) (fun a => wire (v a) ++ z32) fun a => by
    have := h a; have := small a; rw [List.length_append, wire_length, show z32.length = 32 from rfl]; omega
  have hM := c.valid.2.2.1.2
  have : c.M * 2 ^ 23 ≤ 128 * 2 ^ 23 := Nat.mul_le_mul_right _ hM
  show (ofFn fun a => wire (v a) ++ z32).flatten.length < 2 ^ 32
  omega

/-! ## Speaking and tossing -/
theorem speak_deal {C : Engine.Witness.Crew c.p lock c.k} {r t f ys} (h : shape rid D = .deal r t f) (hP : P ≤ 2 ^ 28) :
    Does calm ω g (speak zero key n (ent rid D P j pts)) s fun y _ => ∃ v made, y = .ok (v, ent rid (C.dealt D ⟨r, t⟩ ys) P j pts, made) := by
  obtain ⟨f₀, hb, -⟩ := Plan.map_eq_deal ((blank_shape (key := key) D P j pts).trans h)
  unfold speak
  simp only [hb]
  rw [if_neg (show ¬ 2 ^ 28 < (ent rid D P j pts).y.pairs from not_lt.2 hP)]
  refine does_any _ fun out s' => ?_
  split
  · exact does_any _ fun _ _ => ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
theorem speak_stay (h : (∃ v f, shape rid D = .show v f) ∨ (∃ f, shape rid D = .echo f) ∨ ∃ v f, shape rid D = .list v f) :
    Does calm ω g (speak zero key n (ent rid D P j pts)) s fun y _ => ∃ v pts' made, y = .ok (v, ent rid D P j pts', made) := by
  unfold speak
  rcases h with ⟨v, f, h⟩ | ⟨f, h⟩ | ⟨v, f, h⟩
  · obtain ⟨_, _, hb, -⟩ := Plan.map_eq_show ((blank_shape (key := key) D P j pts).trans h)
    simp only [hb]; exact does_any _ fun _ _ => ⟨_, _, _, rfl⟩
  · obtain ⟨_, hb, -⟩ := Plan.map_eq_echo ((blank_shape (key := key) D P j pts).trans h)
    simp only [hb]; exact does_any _ fun _ _ => ⟨_, _, _, rfl⟩
  · obtain ⟨_, _, hb, -⟩ := Plan.map_eq_list ((blank_shape (key := key) D P j pts).trans h)
    simp only [hb]; exact does_any _ fun _ _ => ⟨_, _, _, rfl⟩
theorem speak_pass {a} (h : shape rid D = .pass a) :
    Does calm ω g (speak zero key n (ent rid D P j pts)) s fun y _ => y = .ok ([], passed rid D P j pts, false) := by
  obtain ⟨_, hb, -⟩ := Plan.map_eq_pass ((blank_shape (key := key) D P j pts).trans h)
  unfold speak; simp only [hb]; rfl
theorem toss_none (h : ∀ t f, shape rid D ≠ .coin t f) : toss zero key n (ent rid D P j pts) = pure (ent rid D P j pts, none) := by
  unfold toss
  split
  · rename_i t f hb
    exact absurd ((blank_shape (key := key) D P j pts).symm.trans (by rw [hb]; rfl)) (h _ _)
  · rfl
/-- The coins of the batch. -/
def coins (rid : Rid c.p) (V : List (Input c.k)) (t : Tag) : Ext Fq := cooked calm (.coin (.inl (rid, V), t))
theorem toss_coin {t f} (h : shape rid D = .coin t f) : Does calm ω g (toss zero key n (ent rid D P j pts)) s fun y _ =>
    y.1 = ent rid (D.next (.coin (coins rid (Input.hashed D.V) t))) P j pts := by
  obtain ⟨_, hb, -⟩ := Plan.map_eq_coin ((blank_shape (key := key) D P j pts).trans h)
  unfold toss
  simp only [hb]
  exact does_any _ fun _ s' => (does_move (mv := .coin (.inl (rid, Input.hashed D.V), t)) (Φ := fun r _ => r = coins rid (Input.hashed D.V) t)
    (show _ = _ from rfl)).bind fun r _ e => by subst e; rfl

/-! ## Hearing -/
section
variable [Wide]
theorem taken_eq {v} (hv : v = fun i => D.mail (.inl i) j) : Does calm ω g ((ent rid D P j pts).taken zero key n v) s fun y _ =>
    y = ent rid D.taken P j pts := does_any _ fun _ _ => by
  subst hv; show _ = _; simp only [ent, Engine.Witness.Desk.taken, List.map_append]; rfl
theorem hear_take {f b v} (h : shape rid D = .take f)
    (hr : readDelivery (fun i => sentCount (g := c.g) (D.cs.getLastD ⟨0, 0⟩) i j) b = some (fun i => D.mail (.inl i) j, v)) :
    Does calm ω g (hear zero key n (ent rid D P j pts) k b) s fun y _ => y = .ok (ent rid D.taken P j pts) := by
  obtain ⟨_, hb, -⟩ := Plan.map_eq_take ((blank_shape (key := key) D P j pts).trans h)
  unfold hear
  simp only [hb]
  rw [show readDelivery (fun i => sentCount (g := c.g) ((ent rid D P j pts).y.counts.getLastD ⟨0, 0⟩) i (ent rid D P j pts).j) b = _ from hr]
  exact (taken_eq rfl).bind (f := fun a => pure (Except.ok a)) fun _ _ e => by subst e; rfl
theorem hear_echo_take {f b} (h : shape rid D = .echo (.take f)) (made : ∀ a ∉ c.Ch, (a, rid, D.V) ∈ k.echoes)
    (hr : readDelivery (fun i => sentCount (g := c.g) (D.cs.getLastD ⟨0, 0⟩) i j) b = some (fun i => D.mail (.inl i) j, fun _ => z32)) :
    Does calm ω g (hear zero key n (ent rid D P j pts) k b) s fun y _ => y = .ok (ent rid (D.next .echoed).taken P j pts) := by
  obtain ⟨_, hb, e⟩ := Plan.map_eq_echo ((blank_shape (key := key) D P j pts).trans h)
  obtain ⟨_, rfl, -⟩ := Plan.map_eq_take e.symm
  unfold hear
  simp only [hb]
  rw [show readDelivery (fun i => sentCount (g := c.g) ((ent rid D P j pts).y.counts.getLastD ⟨0, 0⟩) i (ent rid D P j pts).j) b = _ from hr]
  dsimp only
  rw [if_pos ⟨fun i _ => (mac_zero ..).symm, made⟩]
  exact does_any _ fun _ _ => (taken_eq (D := D.next .echoed) rfl).bind (f := fun a => pure (Except.ok a)) fun _ _ e => by subst e; rfl
theorem hear_echo {f b} (h : shape rid D = .echo f) (nt : ∀ f', f ≠ .take f') (made : ∀ a ∉ c.Ch, (a, rid, D.V) ∈ k.echoes)
    (hr : readDelivery 0 b = some (fun _ : Fin c.M => [], fun _ => z32)) :
    Does calm ω g (hear zero key n (ent rid D P j pts) k b) s fun y _ => y = .ok (ent rid (D.next .echoed) P j pts) := by
  obtain ⟨f₀, hb, e⟩ := Plan.map_eq_echo ((blank_shape (key := key) D P j pts).trans h)
  unfold hear
  dsimp only
  have m := fun t => mac_zero (key := key) (ent rid D P j pts) (t := t)
  generalize (ent rid D P j pts).blank zero key = x at hb ⊢
  subst hb
  cases f₀ <;> first
    | exact absurd e (nt _)
    | (simp only [hr]; rw [if_pos ⟨fun i _ => (m ..).symm, made⟩]; exact does_any _ fun _ _ => rfl)
theorem hear_show {v f b o} (h : shape rid D = .show v f) (hr : readLanes c.k v.length b = some o) :
    Does calm ω g (hear zero key n (ent rid D P j pts) k b) s fun y _ =>
      y = .ok (ent rid (D.next (.shown o)) (P + (v.map (·.pairs.length)).sum) j pts) := by
  obtain ⟨v₀, _, hb, rfl, -⟩ := Plan.map_eq_show ((blank_shape (key := key) D P j pts).trans h)
  unfold hear
  simp only [hb]
  rw [List.length_map] at hr
  rw [hr]
  exact does_any _ fun _ _ => by show _ = _; simp only [List.map_map, Function.comp_def, Show.map, List.length_map]; rfl
theorem hear_list {v b v' f'} {L : Fin c.M → List Fq} (h : nodeOf GyreHelped.expand (own c) ω rid pk j D = .list v' f') (hv : v'.length = v) (op : Opens (p := c.p) j v' L)
    (mine : pts = v'.map (·.1)) (hr : readLists c.M v b = some L) :
    Does calm ω g (hear zero key n (ent rid D P j pts) k b) s fun y _ => y = .ok (ent rid (D.next (.listed (polysOf c.M v L))) P j pts) := by
  have e := (blank_shape (key := key) D P j pts).trans (node_shape (ω := ω) (rid := rid) (pk := pk) D j).symm
  rw [h] at e
  obtain ⟨v₀, _, hb, e, -⟩ := Plan.map_eq_list e
  have l : v₀.length = v := by rw [← hv]; simpa using (congrArg List.length e).symm
  have d (i) : (v₀.getD i (0, 0)).2 = (v'.getD i (0, 0)).2 := by
    have := congrArg (fun x => (x.getD i (nil 0, 0)).2) e
    simp only [show (nil 0, 0) = Prod.map nil id ((0 : Fq), 0) from rfl, List.getD_map] at this
    exact this.symm
  unfold hear
  simp only [hb]
  rw [l, hr]
  dsimp only
  rw [if_neg (show ¬ L (ent rid D P j pts).j ≠ (ent rid D P j pts).own from not_not.2 (op.2.1.trans mine.symm)), if_pos fun i hi => d i ▸ op.2.2 i (hv ▸ hi)]
  exact does_any _ fun _ _ => rfl
end

/-! ## The whole batch -/
section
variable (key ω rid pk sg)
/-- The messages `b` bring each helper from `e` to the record `D`, before it speaks. -/
def Sends (e : Fin c.M → List Fq → Entry c) (Q : Rec c → Prop) (b : Fin c.M → Bytes) (D : Desk c.p c.k) (P : ℕ) : Prop :=
  ∀ j ∉ c.Ch, ∀ st pts g, Base key ω rid pk sg st → Q st.record → st.book.procs (rid.nonces j) = some (e j pts) → ∀ Ψ,
    (∀ s coin, Does calm ω g (send key (rid.nonces j) (e j pts) st.book (ent rid D P j pts) coin) s Ψ) →
    Does calm ω g (round zero key (rid.nonces j) (e j pts) st.book (b j)) st.record Ψ
def Hears (D₀ : Desk c.p c.k) (P₀ : ℕ) (Q : Rec c → Prop) (b : Fin c.M → Bytes) (D : Desk c.p c.k) (P : ℕ) : Prop :=
  ∀ j ∉ c.Ch, ∀ st pts g, Base key ω rid pk sg st → Q st.record → st.book.procs (rid.nonces j) = some (ent rid D₀ P₀ j pts) →
    Does calm ω g (hear zero key (rid.nonces j) (ent rid D₀ P₀ j pts) st.book (b j)) st.record fun y _ => y = .ok (ent rid D P j pts)
def Mono (Q : Rec c → Prop) : Prop := ∀ s s', Extends s s' → Q s → Q s'
abbrev Short (b : Fin c.M → Bytes) : Prop := ∀ j, Small (b j)
/-- All honest helpers have passed at a record in `Φ`. -/
def Done (Φ : Desk c.p c.k → Prop) (st : State c) : Prop := ∃ D P, Φ D ∧ Stands key ω rid pk sg (passed rid D P) st
end
theorem shape_next (D : Desk c.p c.k) (e) : shape rid (D.next e) = (shape rid D).after e := by
  show (skel c rid.task).run (D.V ++ [e]) = _; rw [Plan.run_append]; rfl
theorem drive [Wide] (step : ∀ n b, Step zero key (.round n b)) (inj : ∀ i j, i ∉ c.Ch → j ∉ c.Ch → rid.nonces i = rid.nonces j → i = j)
    {Φ} {D : Desk c.p c.k} (t : Trace (signCrew (L := lock) rid pk) (nodeOf GyreHelped.expand (own c) ω rid pk) (coins rid) Φ D) (clean : Clean D) (P : ℕ)
    (cs : (D.cs.getLastD ⟨0, 0⟩).random ≤ 2 ^ 20 ∧ (D.cs.getLastD ⟨0, 0⟩).cover ≤ 2 ^ 20) :
    let goes (A : State c → Prop) := Leads zero key calm ω A (Done key ω rid pk sg Φ)
    (Nice (shape rid D) 1 P → ∀ e Q b, Mono Q → (Short b) → Sends key ω rid pk sg e Q b D P →
      goes fun st => Stands key ω rid pk sg e st ∧ Q st.record) ∧
    (∀ m, m ≠ 2 → m ≠ 1 → Nice (shape rid D) m P → (∀ f, shape rid D ≠ .take f) → ∀ D₀ P₀ Q b, Mono Q → (Short b) →
      Hears key ω rid pk sg D₀ P₀ Q b D P → goes fun st => Stands key ω rid pk sg (ent rid D₀ P₀) st ∧ Q st.record) ∧
    (∀ m, Nice (shape rid D) m P → (m = 2 ∨ (∃ v f, shape rid D = .show v f) ∨ (∃ f, shape rid D = .echo f) ∨ ∃ v f, shape rid D = .list v f) →
      goes (Stands key ω rid pk sg (ent rid D P))) ∧
    (Nice (shape rid D) 3 P → ∀ D₀, D = D₀.next .echoed → (∀ j, ∃ f, nodeOf GyreHelped.expand (own c) ω rid pk j D₀ = .echo f) →
      goes (Stands key ω rid pk sg (ent rid D₀ P))) := by
  intro goes
  have j₀ : Fin c.M := ⟨0, by have := c.valid.2.2.1.1; omega⟩
  have top : Mono (c := c) fun _ => True := fun _ _ _ _ => trivial
  have sh (D : Desk c.p c.k) := node_shape (ω := ω) (rid := rid) (pk := pk) D j₀
  have plain {D P} (h : goes fun st => Stands key ω rid pk sg (ent rid D P) st ∧ True) : goes (Stands key ω rid pk sg (ent rid D P)) :=
    (Leads.of_le fun _ a => ⟨a, trivial⟩).trans h
  -- a helper that has heard and finds no coin speaks
  have noCoin {D P D₀ P₀ Q b} (nc : ∀ t f, shape rid D ≠ .coin t f) (h : Hears key ω rid pk sg D₀ P₀ Q b D P) :
      Sends key ω rid pk sg (ent rid D₀ P₀) Q b D P := fun j hj st pts g a q e Ψ hΨ =>
    does_round rfl (h j hj st pts g a q e) fun s' => by rw [toss_none nc]; exact hΨ _ _
  have stay {D P e Q b} (k : (∃ v f, shape rid D = .show v f) ∨ (∃ f, shape rid D = .echo f) ∨ ∃ v f, shape rid D = .list v f)
      (mono : Mono Q) (small : Short b) (h : Sends key ω rid pk sg e Q b D P) (next : goes (Stands key ω rid pk sg (ent rid D P))) :
      goes fun st => Stands key ω rid pk sg e st ∧ Q st.record :=
    (sweep step inj Q mono b small fun j hj st pts g a q e => h j hj st pts g a q e _ fun s coin =>
      does_send ((speak_stay k).mono fun y _ ⟨v, pts', made, hy⟩ => ⟨v, _, made, hy, fun l => ⟨rfl, pts', l, rfl⟩⟩)).trans next
  -- after an echo all honest entries are in the log
  have echoed {D₀ P} (cl : Clean D₀) (hn : ∀ j, ∃ f, nodeOf GyreHelped.expand (own c) ω rid pk j D₀ = .echo f)
      (h : goes fun st => Stands key ω rid pk sg (ent rid D₀ P) st ∧ ∀ a ∉ c.Ch, (a, Said.echo rid D₀.V) ∈ st.record.said) :
      goes (Stands key ω rid pk sg (ent rid D₀ P)) :=
    (Leads.of_le fun st a => ⟨a, fun j hj => let ⟨_, e⟩ := a.2 j hj; (a.1.node cl hj e).2 (hn j)⟩).trans h
  have said (V) : Mono (c := c) fun s => ∀ a ∉ c.Ch, (a, Said.echo rid V) ∈ s.said := fun _ _ x h a ha => x.said.subset (h a ha)
  have quiet {D P} (cl : Clean D) (nt : ∀ f, shape rid D ≠ .take f) (B : ∀ D₀ P₀ Q b, Mono Q → (Short b) →
      Hears key ω rid pk sg D₀ P₀ Q b D P → goes fun st => Stands key ω rid pk sg (ent rid D₀ P₀) st ∧ Q st.record) (D₀) (e : D = D₀.next .echoed)
      (hn : ∀ j, ∃ f, nodeOf GyreHelped.expand (own c) ω rid pk j D₀ = .echo f) : goes (Stands key ω rid pk sg (ent rid D₀ P)) := by
    subst e
    obtain ⟨f, hf⟩ := hn j₀
    have h0 := (sh D₀).symm.trans (congrArg _ hf)
    have d := delivery (c := c) (len := 0) (v := fun _ => []) (fun _ => rfl) fun _ => Nat.zero_le _
    refine echoed cl hn (B _ _ _ _ (said _) (fun _ => d.2) fun j hj st pts g a q _ => hear_echo h0 (fun f' e => nt f' ?_)
      (fun x hx => (a.fine.1.procs.echoes ..).1 (q x hx)) d.1)
    rw [shape_next, show shape rid D₀ = _ from h0]; exact e
  induction t generalizing P with
  | @pass D hn h =>
    obtain ⟨a, ha⟩ := hn j₀
    have h0 : shape rid D = .pass _ := (sh D).symm.trans (congrArg _ ha)
    have A (e Q b) (mono : Mono Q) (small : Short b) (hs : Sends key ω rid pk sg e Q b D P) :
        goes fun st => Stands key ω rid pk sg e st ∧ Q st.record :=
      (sweep step inj Q mono b small fun j hj st pts g a q e => hs j hj st pts g a q e _ fun s coin =>
        does_send ((speak_pass h0).mono fun y _ hy => ⟨_, _, _, hy, fun l => ⟨rfl, pts, l, rfl⟩⟩)).trans (.of_le fun st a => ⟨D, P, h, a⟩)
    have B (D₀ P₀ Q b mono small hs) := A _ Q b mono small (noCoin (D₀ := D₀) (P₀ := P₀) (by simp [h0]) hs)
    refine ⟨fun _ => A, fun _ _ _ _ _ => B, fun m nice k => ?_, fun _ => quiet clean (by simp [h0]) B⟩
    rw [h0] at nice k; simp at k; exact absurd k nice
  | @deal D r n ys hn _ ih =>
    obtain ⟨f, hf⟩ := hn j₀
    have h0 : shape rid D = .deal r n _ := (sh D).symm.trans (congrArg _ hf)
    have A {m} (nice : Nice (shape rid D) m P) (e Q b) (mono : Mono Q) (small : Short b) (hs : Sends key ω rid pk sg e Q b D P) :
        goes fun st => Stands key ω rid pk sg e st ∧ Q st.record := by
      rw [h0] at nice
      refine (sweep step inj Q mono b small fun j hj st pts g a q e => hs j hj st pts g a q e _ fun s coin =>
        does_send ((speak_deal (C := signCrew rid pk) (ys := ys) h0 nice.2.1).mono fun y _ ⟨v, made, hy⟩ =>
          ⟨v, _, made, hy, fun l => ⟨rfl, pts, l, rfl⟩⟩)).trans ((ih clean P ?_).2.2.1 2 ?_ (.inl rfl))
      · simpa [Engine.Witness.Crew.dealt] using nice.2.2.imp_right And.left
      · rw [show shape rid ((signCrew (L := lock) rid pk).dealt D ⟨r, n⟩ ys) = _ from shape_next D .dealt, h0]; exact nice.2.2.2.2
    refine ⟨A, fun m _ _ nice _ D₀ P₀ Q b mono small hs => A nice _ Q b mono small (noCoin (by simp [h0]) hs), fun m nice k => ?_,
      fun nice => quiet clean (by simp [h0]) fun D₀ P₀ Q b mono small hs => A nice _ Q b mono small (noCoin (by simp [h0]) hs)⟩
    rw [h0] at nice k; simp at k; exact absurd k nice.1
  | @take D hn len none _ ih =>
    obtain ⟨f, hf⟩ := hn j₀
    have h0 : shape rid D = .take _ := (sh D).symm.trans (congrArg _ hf)
    have cl : Clean D.taken := fun x hx => (List.mem_append.1 hx).elim (clean x) fun e => List.mem_singleton.1 e ▸ none
    have nx : shape rid D.taken = f.map nil forget := (shape_next D .taken).trans (by rw [h0]; rfl)
    have d (j : Fin c.M) := delivery (c := c) (len := fun i => sentCount (g := c.g) (D.cs.getLastD ⟨0, 0⟩) i j) (fun i => len i j) fun i => by
      have v : Valid c.g := ⟨c.ok.1, c.valid.2.2.1⟩
      have := dealings_le v (D.cs.getLastD ⟨0, 0⟩).random
      have := dealings_le v (D.cs.getLastD ⟨0, 0⟩).cover
      rw [sentCount_eq]; split_ifs <;> omega
    have B {m} (nice : Nice (shape rid D) m P) := (ih cl P cs).2.1 0 (by decide) (by decide) (by rw [h0] at nice; rw [nx]; exact nice.2)
      (fun f' e => by rw [h0] at nice; have := nice.2; rw [← nx, e] at this; simp [Nice] at this)
    refine ⟨fun nice => ?_, fun m _ _ _ nt => absurd h0 (nt _), fun m nice _ => plain (B nice _ _ _ _ top (fun j => (d j).2)
      fun j _ _ _ _ _ _ _ => hear_take h0 (d j).1), fun nice D₀ e hn₀ => ?_⟩
    · rw [h0] at nice; simp [Nice] at nice
    · subst e
      obtain ⟨f₀, hf₀⟩ := hn₀ j₀
      have h1 : shape rid D₀ = .echo _ := (sh D₀).symm.trans (congrArg _ hf₀)
      rw [shape_next, h1] at h0
      exact echoed clean hn₀ (B nice _ _ _ _ (said _) (fun j => (d j).2) fun j hj st pts g a q _ =>
        hear_echo_take (h1.trans (congrArg _ h0)) (fun x hx => (a.fine.1.procs.echoes ..).1 (q x hx)) (d j).1)
  | @shown D o hn _ ih =>
    obtain ⟨v, f, hf, ho⟩ := hn j₀
    have h0 : shape rid D = .show _ _ := (sh D).symm.trans (congrArg _ hf)
    have C (m) (nice : Nice (shape rid D) m P) : goes (Stands key ω rid pk sg (ent rid D P)) := by
      rw [h0] at nice
      have hk : c.k ≤ 128 := by have := c.valid.2.1; have := c.valid.2.2.1.2; omega
      have l : o.length = (v.map (Show.map nil)).length := by rw [List.length_map, ho]
      have hl : c.p.κ * o.length ≤ 128 * 2 ^ 20 := Nat.mul_le_mul hk (l ▸ nice.2.1)
      have nx : shape rid (D.next (.shown o)) = (f o).map nil forget := (shape_next D _).trans (by rw [h0]; exact if_pos l)
      refine plain ((ih clean _ cs).2.1 0 (by decide) (by decide) (nx ▸ nice.2.2 o l) (fun f' e => ?_) _ _ _ (fun _ => wire (o.flatMap ofFn)) top
        (fun _ => ?_) fun j _ _ _ _ _ _ _ => hear_show h0 (l ▸ GyreHelpedBatch.Witness.read_lanes o (by omega)))
      · have : Nice ((f o).map nil forget) 0 _ := nice.2.2 o l
        rw [← nx, e] at this; simp [Nice] at this
      · rw [GyreHelped.Small, wire_length, lanes_length]; omega
    have k : (∃ v f, shape rid D = .show v f) ∨ (∃ f, shape rid D = .echo f) ∨ ∃ v f, shape rid D = .list v f := .inl ⟨_, _, h0⟩
    exact ⟨fun nice e Q b mono small hs => stay k mono small hs (C _ nice),
      fun m _ _ nice _ _ _ Q b mono small hs => stay k mono small (noCoin (by simp [h0]) hs) (C _ nice), fun m nice _ => C m nice,
      fun nice => quiet clean (by simp [h0]) fun _ _ Q b mono small hs => stay k mono small (noCoin (by simp [h0]) hs) (C _ nice)⟩
  | @echo D hn _ ih =>
    obtain ⟨f, hf⟩ := hn j₀
    have h0 : shape rid D = .echo _ := (sh D).symm.trans (congrArg _ hf)
    have C (m) (nice : Nice (shape rid D) m P) : goes (Stands key ω rid pk sg (ent rid D P)) :=
      (ih clean P cs).2.2.2 (by rw [shape_next, h0]; rw [h0] at nice; exact nice) D rfl hn
    have k : (∃ v f, shape rid D = .show v f) ∨ (∃ f, shape rid D = .echo f) ∨ ∃ v f, shape rid D = .list v f := .inr (.inl ⟨_, h0⟩)
    exact ⟨fun nice e Q b mono small hs => stay k mono small hs (C _ nice),
      fun m _ _ nice _ _ _ Q b mono small hs => stay k mono small (noCoin (by simp [h0]) hs) (C _ nice), fun m nice _ => C m nice,
      fun nice => quiet clean (by simp [h0]) fun _ _ Q b mono small hs => stay k mono small (noCoin (by simp [h0]) hs) (C _ nice)⟩
  | @list D n Ls hn _ ih =>
    obtain ⟨v, f, hf, hv, op⟩ := hn j₀
    have h0 : shape rid D = .list _ _ := (sh D).symm.trans (congrArg _ hf)
    have C (m) (nice : Nice (shape rid D) m P) : goes (Stands key ω rid pk sg (ent rid D P)) := by
      rw [h0] at nice
      have hn' : n ≤ 64 := by simpa [hv] using nice.2.1
      have len (a) : (Ls a).length = n := (op.1 a).trans hv
      have nx : shape rid (D.next (.listed (polysOf c.M n Ls))) = (f (polysOf c.M n Ls)).map nil forget :=
        (shape_next D _).trans (by rw [h0]; exact if_pos (by simp [polysOf, hv]))
      refine plain ((ih clean _ cs).2.1 0 (by decide) (by decide) (by rw [nx]; exact nice.2.2 _) (fun f' e => ?_) _ _ _
        (fun _ => le 4 c.M ++ (ofFn fun a => wire (Ls a)).flatten) top (fun _ => ?_) fun j hj st pts _ a _ e => ?_)
      · have : Nice ((f (polysOf c.M n Ls)).map nil forget) 0 _ := nice.2.2 _
        rw [← nx, e] at this; simp [Nice] at this
      · have := GyreHelpedBatch.Witness.flatten_le (n := 2 ^ 10) (fun a => wire (Ls a)) fun a => by rw [wire_length, len]; omega
        have hM : c.p.M ≤ 128 := c.valid.2.2.1.2
        have : c.p.M * 2 ^ 10 ≤ 128 * 2 ^ 10 := Nat.mul_le_mul_right _ hM
        rw [GyreHelped.Small, List.length_append, le_length]; omega
      · obtain ⟨v', f', h1, h2, h3⟩ := hn j
        exact hear_list h1 h2 h3 ((a.node clean hj e).1 _ _ h1) (GyreHelpedBatch.Witness.read_lists len (by omega))
    have k : (∃ v f, shape rid D = .show v f) ∨ (∃ f, shape rid D = .echo f) ∨ ∃ v f, shape rid D = .list v f := .inr (.inr ⟨_, _, h0⟩)
    exact ⟨fun nice e Q b mono small hs => stay k mono small hs (C _ nice),
      fun m _ _ nice _ _ _ Q b mono small hs => stay k mono small (noCoin (by simp [h0]) hs) (C _ nice), fun m nice _ => C m nice,
      fun nice => quiet clean (by simp [h0]) fun _ _ Q b mono small hs => stay k mono small (noCoin (by simp [h0]) hs) (C _ nice)⟩
  | @coin D t hn _ ih =>
    obtain ⟨f, hf⟩ := hn j₀
    have h0 : shape rid D = .coin _ _ := (sh D).symm.trans (congrArg _ hf)
    have B {m} (nice : Nice (shape rid D) m P) (D₀ P₀ Q b) (mono : Mono Q) (small : Short b)
        (hs : Hears key ω rid pk sg D₀ P₀ Q b D P) : goes fun st => Stands key ω rid pk sg (ent rid D₀ P₀) st ∧ Q st.record :=
      (ih clean P cs).1 (by rw [shape_next, h0]; rw [h0] at nice; exact nice.2 _) _ Q b mono small fun j hj st pts g a q e Ψ hΨ =>
        does_round rfl (hs j hj st pts g a q e) fun s' => (toss_coin h0).bind fun x s'' hx => by rw [hx]; exact hΨ _ _
    refine ⟨fun nice => ?_, fun m _ _ nice _ => B nice, fun m nice k => ?_, fun nice => quiet clean (by simp [h0]) (B nice)⟩
    · rw [h0] at nice; simp [Nice] at nice
    · rw [h0] at nice k; simp at k; subst k; simp [Nice] at nice
end Refine.GyreHelpedBatch.Play.Witness
