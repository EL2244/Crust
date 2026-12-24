import MoulinUnaided.Refused.Keyed.Proof.Run
import Block.Active.Proof.Apart.Reply
import Block.Active.Proof.Game.EngineReads
import Block.Active.Proof.Apart.Forgets
import Block.Joined.Proof.Game.Counts
/-! # What a move in the engine reads -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.EngineWire.Keyed
open MoulinUnaided.EngineWire
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinBlock.EngineWire.Apart MoulinUnaided.Active.Keyed
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {Φ : Wider Γ} {ρ : Rules G} {L : Limits} {s : Crs G}
  (Has : MoulinBlock.Engine.Party G → Handle G → Prop) (En : F.W → MoulinBlock.Engine.Task G → Prop)

/-- Streams under keys that their readers hold, and outputs for tasks that were noted. -/
def good : Top F ⊕ Read G → Prop | .inl (.enter v e) => En v e.t | .inl _ => True | .inr (i, x) => ∃ j, i = some j ∧ Has j x.handle
def primOk : Op F ⊕ Prim Γ → Prop
  | .inl _ => False
  | .inr (.tag _ i j d _) | .inr (.test _ j i d ..) => j ∉ G.C → Has i (keyFor (nameOf d) i j)
  | .inr (.encrypt n i j _) => j ∉ G.C → Has i (keyFor n i j)
  | .inr (.receive n i _) => ∀ j ∈ n.1.old.erase i, j ∉ G.C → Has i (keyFor n i j)
  | .inr _ => True
abbrev host (ρ : Rules G) (s : Crs G) (x : Op F ⊕ Prim Γ) (z : Held Γ) := Named.ground ρ s (.inl x) z
variable {Has En}
theorem ground_prim (x : Op F ⊕ Prim Γ) (z : Held Γ) (h : primOk Has x) : Fine (good Has En) any (·.2.1 = z.1) (host ρ s x z) := by
  have one (o : MoulinBlock.Engine.Party G) (k : Named Γ) (j y) (h : j ∉ G.C → Has o (handle y)) : Fine (good Has En) any (fun _ => True)
      ((stream k o j y).via fun y => (.ask (.inr (some o, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)) := by
    unfold stream; split_ifs with c
    exacts [trivial, ⟨⟨o, rfl, h c⟩, fun _ _ => trivial⟩]
  rcases x with x | x
  · exact h.elim
  cases x with
  | toss x => exact Fine.map ((Fine.calls (Prog.Calls.serve (o := fun _ => false) (o' := fun _ => true) (k := 0) (fun _ _ => by exact fun _ => trivial)
      (.none _ 0) _) nofun).mono fun _ _ => rfl)
  | tag e i j d x => exact Fine.map (via_map .. ▸ Fine.map ((one _ _ _ _ fun c => (handle_tag e x).symm ▸ h c).mono fun _ _ => rfl))
  | test e j i d x t => exact Fine.map (via_map .. ▸ Fine.map ((one _ _ _ _ fun c => (handle_tag e x).symm ▸ keyFor_comm .. ▸ h c).mono fun _ _ => rfl))
  | encrypt n i j m => exact Fine.map (via_map .. ▸ Fine.map ((one i _ j (.inr (n, i, j)) h).mono fun _ _ => rfl))
  | receive n i sum =>
    refine Fine.map ?_
    simp only [primitives, via_map, via_list]
    refine Fine.map (Fine.mono (P := fun _ => True) (Fine.mapM fun j m => Fine.map (one _ _ _ _ fun c => ?_)) fun _ _ => by trivial)
    have := h j ((mem_sort _).1 m) c; rwa [← keyFor_comm] at this
  | key => exact rfl
theorem code_run {P : β → Prop} {p : Code F Γ β} (h : Fine (primOk Has) any P p) (z : Held Γ) :
    Fine (good Has En) any (fun r => P r.1 ∧ r.2.1 = z.1) (p.serve (host ρ s) z) :=
  Fine.serve (I := (·.1 = z.1)) (fun x z' o e => (ground_prim x z' o).mono fun _ q => ⟨trivial, q.trans e⟩) h rfl
section
variable {i : MoulinBlock.Engine.Party G} {d : Digest G} (H : ∀ j ∈ (d.1.old ∪ d.1.new).erase i, j ∉ G.C → Has i (keyFor (nameOf d) i j))
include H
theorem tested_run (e x tags) : Fine (primOk Has) any (fun _ => True) (tested (F := F) (Γ := Γ) i e d x tags) := by
  unfold tested
  exact Fine.map (Fine.mapM fun j m => ⟨H j (erase_subset_erase _ (senders_sub e _) ((mem_sort _).1 m)), fun _ _ => trivial⟩)
theorem hear_run (r sum tags e) : Fine (primOk Has) any (fun _ => True) (hear (F := F) (Γ := Γ) i d r sum tags (some e)) := by
  have rc : primOk (F := F) (Γ := Γ) Has (.inr (.receive (nameOf d) i sum)) := fun j m => H j (erase_subset_erase _ subset_union_left m)
  refine (tested_run H ..).bind fun ok _ => .ite (fun _ => .ite (fun _ => ⟨trivial, fun v _ => ?_⟩) fun _ => ?_) fun _ => trivial
  · cases v with
    | none => trivial
    | some v => exact .ite (fun _ => ⟨rc, fun _ _ => trivial⟩) fun _ => trivial
  · exact .ite (fun _ => ⟨rc, fun _ _ => trivial⟩) fun _ => trivial
theorem emit_run (m : Said G) : Fine (primOk Has) any (fun _ => True) (emit (F := F) (Γ := Γ) i d m) := by
  obtain ⟨body, _ | e, dealing⟩ := m
  · trivial
  have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, Fine (primOk Has) any (fun _ => True) (k y)) : Fine (primOk Has) any (fun _ => True)
      ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) :=
    Fine.bind (P := fun _ => True) (Fine.mapM fun j m => by exact ⟨H j ((mem_sort _).1 m), fun _ _ => trivial⟩) fun _ _ => hk _
  have last {k : List MoulinBlock.Engine.Dealt → Code F Γ (Message Γ)} (hk : ∀ y, Fine (primOk Has) any (fun _ => True) (k y)) : Fine (primOk Has) any (fun _ => True)
      ((((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (F := F) (Γ := Γ) (.encrypt (nameOf d) i j (dealing j)))) >>= k) :=
    Fine.bind (P := fun _ => True) (Fine.mapM fun j m => by exact ⟨H j (erase_subset_erase _ subset_union_right ((mem_sort _).1 m)), fun _ _ => trivial⟩) fun _ _ => hk _
  refine .ite (fun _ => ⟨trivial, fun x _ => ?_⟩) fun _ => ?_
  all_goals exact tail _ fun _ => .ite (fun _ => last fun _ => trivial) fun _ => trivial
end

/-! ## The parties' steps -/
def enters : Top F → Bool | .enter .. => true | _ => false
theorem op_run {x : Op F} {z : Held Γ} {P} (h : Fine (fun y => good Has En (.inl y)) any P (ofCoins (parties ρ s x z.1))) :
    Fine (good Has En) any (fun r => P (r.1, r.2.1)) ((op x).serve (host ρ s) z) := by
  rw [show op (Γ := Γ) x = call (R := Two (Op.Ans F) (Prim.Ans Γ)) (.inl x) from rfl, serve_call]
  exact Fine.map (Fine.via (fun y o => by exact ⟨o, fun _ _ => trivial⟩) h)
theorem no_enter {p : Mid F β} (h : MoulinUnaided.Joined.Cnt enters p 0) : Fine (fun y => good Has En (.inl y)) any (fun _ => True) (ofCoins p) :=
  Fine.calls (coins_calls h) fun y e => by cases y <;> first | trivial | cases e

/-- What the screen notes is what the network holds. -/
structure Holding (rs : List (MoulinBlock.Engine.Party G × MoulinBlock.Engine.Task G)) (N : Nonces G) (mv : Set ℕ) (l : List (MoulinBlock.Engine.Run G)) : Prop where
  runs : rs = l.map fun a => (a.party, a.dg.1)
  lt : ∀ c ∈ mv, c < l.length
  own : ∀ c, N c ≠ none → c < l.length
  run : ∀ c a, l[c]? = some a → Apart.Waits a.dg.2.length a ∧ (a.dg.2 ≠ [] → ∃ ns, N c = some ns ∧ nameOf a.dg = (a.dg.1, ns)) ∧
    (c ∈ mv → a.dg.2 ≠ []) ∧ (a.kept ≠ none → c ∈ mv)
variable {rs : List (MoulinBlock.Engine.Party G × MoulinBlock.Engine.Task G)} {N : Nonces G} {mv : Set ℕ} {z : Held Γ} {D : Desk G}
theorem look_run (f : _ → Code F Γ β) : (op .look >>= f).serve (host ρ s) z =
    (f (z.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))).serve (host ρ s) z := rfl
def Ends (rs : List (MoulinBlock.Engine.Party G × MoulinBlock.Engine.Task G)) (N : Nonces G) (mv : Set ℕ) (r : (β × Desk G) × Held Γ) : Prop := r.1.2.nonces = N ∧ Holding rs N mv r.2.1.runs
section
variable (I : Holding rs D.nonces mv z.1.runs)
include I
theorem start_run (hρ : ρ.Ok) (j t) : Fine (good Has En) any (fun r => Ends (if r.1.1 then rs ++ [(j, t)] else rs) D.nonces mv r)
    ((wire L s.W (.start j t) D).serve (host ρ s) z) := by
  rw [wire, look_run]
  rcases D.matrices L s.W t with _ | W
  · exact ⟨rfl, I⟩
  dsimp only
  split_ifs
  swap; · exact ⟨rfl, I⟩
  rw [serve_seq]
  refine (op_run ((no_enter ?_).leaves (leaves_start hρ j t W _))).bind ?_
  · refine MoulinUnaided.Joined.Cnt.map _ (.ite ((Block.Joined.cnt_advance (fun _ _ => rfl) _ _).bind (m := 0) fun r => ?_) trivial)
    cases r; exacts [Block.Joined.cnt_settle (fun _ _ => rfl) _ _ _ _ _, trivial]
  rintro ⟨m, z'⟩ ⟨-, ⟨rfl, h⟩ | ⟨e, a, h, rfl, d, k, q⟩⟩
  · exact ⟨rfl, (show z'.1.runs = _ from h) ▸ I⟩
  obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 e
  refine ⟨rfl, (show z'.1.runs = _ from h) ▸ ⟨by simp [I.runs, d], fun c m => (I.lt c m).trans (by simp), fun c m => (I.own c m).trans (by simp), fun c b e => ?_⟩⟩
  rcases lt_or_ge c z.1.runs.length with o | o
  · exact I.run c b ((List.getElem?_append_left o).symm.trans e)
  · rw [List.getElem?_append_right o, List.getElem?_singleton] at e
    split_ifs at e; cases e
    exact ⟨by rw [d]; exact q, fun n => absurd (by rw [d]) n, fun m => absurd (I.lt c m) (by omega), fun n => absurd k n⟩
theorem begin_run (c ns) : Fine (good Has En) any (fun r => Ends rs (if r.1.1.isSome then update D.nonces c (some ns) else D.nonces) mv r ∧
    (r.1.1.isSome → D.nonces c = none)) ((wire L s.W (.begin c ns) D).serve (host ρ s) z) := by
  rw [wire, look_run]
  simp only [List.getElem?_map]
  rcases e : z.1.runs[c]? with _ | a
  · exact ⟨⟨rfl, I⟩, nofun⟩
  simp only [Option.map_some]
  split_ifs with h
  swap; · exact ⟨⟨rfl, I⟩, nofun⟩
  rw [serve_seq]
  refine Fine.bind (code_run (Has := Has) (P := fun _ => True) (Fine.map (Fine.mapM fun e _ => .ite (fun _ => Fine.map (by exact ⟨trivial, fun _ _ => trivial⟩))
    fun _ => by trivial)) z) fun r q => ?_
  refine ⟨⟨rfl, q.2 ▸ ⟨I.runs, I.lt, fun k n => ?_, fun k b u => ?_⟩⟩, fun _ => h.1⟩
  · by_cases x : k = c
    exacts [x ▸ (List.getElem?_eq_some_iff.1 e).1, I.own k fun y => n ((update_of_ne x ..).trans y)]
  · obtain ⟨a₁, a₂, a₃⟩ := I.run k b u
    exact ⟨a₁, fun d => (a₂ d).imp fun _ y => ⟨(update_of_ne (fun x => by cases (x ▸ y.1).symm.trans h.1) ..).trans y.1, y.2⟩, a₃⟩
variable {c : ℕ} (H : ∀ y ∈ rs[c]?, ∀ ns ∈ D.nonces c, ∀ j ∈ (y.2.old ∪ y.2.new).erase y.1, j ∉ G.C → Has y.1 (keyFor (y.2, ns) y.1 j))
include H
theorem pass_run (v tags) (m : c ∈ mv) (en : ∀ y ∈ rs[c]?, (honest y.2.old).head? = some y.1 → En v y.2) :
    Fine (good Has En) any (Ends rs D.nonces mv) ((wire L s.W (.pass c v tags) D).serve (host ρ s) z) := by
  rw [wire, look_run]
  simp only [List.getElem?_map]
  rcases e : z.1.runs[c]? with _ | a
  · exact ⟨rfl, I⟩
  simp only [Option.map_some]
  split_ifs
  swap; · exact ⟨rfl, I⟩
  have y : (a.party, a.dg.1) ∈ rs[c]? := by rw [I.runs, List.getElem?_map, e]; rfl
  obtain ⟨-, a₂, a₃, -⟩ := I.run c a e
  obtain ⟨ns, n, name⟩ := a₂ (a₃ m)
  rw [serve_seq]
  refine (code_run (tested_run (name ▸ H _ y ns n) ..) z).bind fun r q => ?_
  split_ifs
  swap; · exact ⟨rfl, q.2 ▸ I⟩
  rw [Common.serve_map]
  refine Fine.map ((op_run (Fine.leaves (P := fun _ => True) ?_ (leaves_pass c v _))).mono fun u h => ⟨rfl, (show u.2.1.runs = _ from h.2) ▸ q.2 ▸ I⟩)
  simp only [parties, q.2, e]
  split_ifs with ld
  swap; · trivial
  rw [ofCoins_fmap]
  refine Fine.map ?_
  simp only [real]
  rcases u : World.entry ρ s ⟨z.1.runs, [], [], []⟩ a with _ | o
  · trivial
  refine ⟨show En v o.t from (show a.dg.1 = o.t from ?_) ▸ en _ y ld.1, fun _ _ => trivial⟩
  simp only [World.entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at u
  obtain ⟨_, -, _, -, u⟩ := u
  cases u; rfl
theorem reply_run (r held sum tags) : Fine (good Has En) any (fun u => Ends rs D.nonces (if u.1.1.isSome then insert c mv else mv) u)
    ((wire L s.W (.reply c r held sum tags) D).serve (host ρ s) z) := by
  rw [wire, look_run]
  simp only [List.getElem?_map]
  rcases e : z.1.runs[c]? with _ | a
  · exact ⟨rfl, I⟩
  rcases n : D.nonces c with _ | ns
  · exact ⟨rfl, I⟩
  have y : (a.party, a.dg.1) ∈ rs[c]? := by rw [I.runs, List.getElem?_map, e]; rfl
  obtain ⟨a₁, a₂, a₃, a₄⟩ := I.run c a e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  refine Eq.mpr (congrArg (fun p => Fine _ _ _ (Prog.serve _ p z)) (show _ = replied D (earlier ((z.1.runs.map fun a =>
      (a.party, a.dg, a.wait.bind (·.1))).take c)) c a (Apart.filled Γ a ns r) held sum tags from ?_)) ?_
  · refine if_congr .rfl (congrArg (hear _ _ _ _ _ _ >>= ·) (funext fun y => ?_)) rfl
    rcases y with _ | y
    · rfl
    exact congrArg (op _ >>= ·) (funext fun m => by cases m <;> rfl)
  have name : nameOf (a.dg.1, Apart.filled Γ a ns r :: a.dg.2) = (a.dg.1, ns) := by
    rcases h : a.dg.2 with _ | ⟨x, y⟩
    · exact congrArg (a.dg.1, ·) (Apart.filled_nonces h ns r)
    · obtain ⟨_, n', e'⟩ := a₂ (by simp [h])
      cases n.symm.trans n'
      simpa only [nameOf, h, List.getLast?_cons_cons] using e'
  generalize Apart.filled Γ a ns r = r' at name ⊢
  unfold replied
  split_ifs
  swap; · exact ⟨rfl, I⟩
  rw [serve_seq]
  have hears : Fine (primOk Has) any (fun _ => True) (hear (F := F) (Γ := Γ) a.party a.dg r' sum tags (a.wait.bind (·.1))) := by
    rcases w : a.wait.bind (·.1) with _ | x
    · trivial
    have d : a.dg.2 ≠ [] := fun d => by
      obtain ⟨⟨o, f⟩, w₁, w₂⟩ := Option.bind_eq_some_iff.1 w
      have := (a₁ o f w₁).2.1 (by rw [d]; rfl)
      cases this.symm.trans w₂
    obtain ⟨_, n', e'⟩ := a₂ d
    cases n.symm.trans n'
    exact hear_run (e' ▸ H _ y ns n) ..
  refine (code_run hears z).bind ?_
  rintro ⟨_ | ⟨v, u⟩, z'⟩ ⟨-, q⟩
  · exact ⟨rfl, q ▸ I⟩
  dsimp only [Option.elim_some] at q ⊢
  have nD := seeding_nonces (D := D) (a := a) (earlier ((z.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))).take c)) v
  generalize seeding _ _ _ _ = D' at nD ⊢
  rw [stepped, serve_seq]
  rcases w : a.wait with _ | ⟨o, f⟩
  · refine (op_run (P := fun u => u = (none, z'.1)) (by rw [step_idle fun _ x => by cases (q ▸ e).symm.trans x; exact w]; rfl)).bind ?_
    rintro ⟨m, z₂⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact ⟨nD, (show z₂.1 = _ from h) ▸ q ▸ I⟩
  have e' : z'.1.runs[c]? = some a := q ▸ e
  refine (op_run ((no_enter ?_).leaves (leaves_step e' w a₁))).bind ?_
  · simp only [parties, e', w]
    exact .map _ (Block.Joined.cnt_settle (fun _ _ => rfl) _ _ _ _ _)
  rintro ⟨m, z₂⟩ ⟨-, b, h, p, d, wt, k⟩
  replace h : z₂.1.runs = z.1.runs.set c b := q ▸ h
  have next {mv' : Set ℕ} (up : ∀ x, x ≠ c → (x ∈ mv' ↔ x ∈ mv)) (kp : b.kept ≠ none → c ∈ mv') : Holding rs D.nonces mv' (z.1.runs.set c b) := by
    refine ⟨?_, fun x m => ?_, fun x m => by rw [List.length_set]; exact I.own x m, fun x a' u => ?_⟩
    · rw [I.runs, List.map_set, p, d]
      refine List.ext_getElem? fun x => ?_
      by_cases h : c = x
      · subst h; rw [List.getElem?_set_self (by simpa using lt), List.getElem?_map, e]; rfl
      · exact (List.getElem?_set_ne h).symm
    · rw [List.length_set]; by_cases h : x = c
      exacts [h ▸ lt, I.lt x ((up x h).1 m)]
    · by_cases h : c = x
      · subst h
        cases (List.getElem?_set_self lt).symm.trans u
        exact ⟨by rw [d]; exact wt, fun _ => ⟨ns, n, by rw [d]; exact name⟩, fun _ => by rw [d]; exact List.cons_ne_nil _ _, kp⟩
      · obtain ⟨b₁, b₂, b₃, b₄⟩ := I.run x a' ((List.getElem?_set_ne h).symm.trans u)
        exact ⟨b₁, b₂, fun m => b₃ ((up x (Ne.symm h)).1 m), fun m => (up x (Ne.symm h)).2 (b₄ m)⟩
  cases m with
  | none => exact ⟨nD, show Holding rs D.nonces mv z₂.1.runs from h ▸ next (fun _ _ => .rfl) fun x => a₄ ((k rfl).2 ▸ x)⟩
  | some m =>
    dsimp only [Option.elim_some]
    rw [Common.serve_map]
    refine Fine.map ((code_run (emit_run (d := (a.dg.1, r' :: a.dg.2)) (name.symm ▸ H _ y ns n) m) z₂).mono fun u g => ?_)
    exact ⟨nD, show Holding rs D.nonces (insert c mv) u.2.1.runs from g.2 ▸ h ▸ next (fun x o => by simp [o]) fun _ => Set.mem_insert ..⟩
end

theorem idle_run {c} (I : Holding rs D.nonces mv z.1.runs) (m : c ∉ mv) (v tags) :
    Fine (·.isRight) any (· = ((none, D), z)) ((wire L s.W (.pass c v tags) D).serve (host (F := F) ρ s) z) := by
  rw [wire, look_run]
  simp only [List.getElem?_map]
  rcases e : z.1.runs[c]? with _ | a
  · exact rfl
  simp only [Option.map_some]
  split_ifs
  swap; · exact rfl
  rw [serve_seq]
  refine Fine.bind (Fine.serve (ok := fun y => ∃ e j i d x t, y = .inr (.test e j i d x t)) (may := any) (P := fun _ => True) (I := (· = z)) ?_
    (Fine.map (Fine.mapM fun j _ => by exact ⟨⟨_, _, _, _, _, _, rfl⟩, fun _ _ => trivial⟩)) rfl) ?_
  · rintro _ _ ⟨e, j, i, d, x, t, rfl⟩ rfl
    refine Fine.map (via_map .. ▸ Fine.map ?_)
    unfold stream; split_ifs
    exacts [⟨trivial, rfl⟩, ⟨rfl, fun _ _ => ⟨trivial, rfl⟩⟩]
  rintro ⟨ok, _⟩ ⟨-, rfl⟩
  split_ifs
  swap; · exact rfl
  rw [Common.serve_map, show op (Γ := Γ) (.pass c v) = call (R := Two (Op.Ans F) (Prim.Ans Γ)) (.inl (.pass c v)) from rfl, serve_call, host, Named.ground,
    pass_idle fun b x => by cases e.symm.trans x; exact by_contra fun k => m ((I.run c a e).2.2.2 k)]
  exact rfl

/-! ## With the layer of pads -/
structure Noted (rs : List (MoulinBlock.Engine.Party G × MoulinBlock.Engine.Task G)) (N : Nonces G) (mv : Set ℕ) (w : Whole Γ) : Prop where
  book : w.1.runs = rs
  ready : ∀ y ∈ w.1.ready, N y.1 = some y.2.1
  desk : w.2.1.nonces = N
  same : Holding rs N mv w.2.2.1.runs
theorem carried_run {ok} {x : Move F Γ} {u : Desk G × Held Γ} {P} (h : Fine ok any P ((wire L s.W x u.1).serve (host ρ s) u.2)) {f : x.Reply → β} :
    Fine ok any (fun r => ∃ m, r.1 = f m ∧ P ((m, r.2.1), r.2.2)) ((f <$> Named.pass x).serve (Named.carried ρ L s) u) := by
  rw [Common.serve_map, show Named.pass (Γ := Γ) x = call (R := Two (Asking F Γ) fun _ => Wide.Ans Γ) (.inl (.inl x)) from rfl, serve_call, Named.carried, wiring, serve_via]
  refine Fine.map (Fine.map ?_)
  rw [show (fun (y : Op F ⊕ Prim Γ) z => (Prog.ask (Sum.inl y) .ret : Prog _ (Asked F Γ) _).serve (Named.ground ρ s) z) = host ρ s from
    funext₂ fun _ _ => serve_call ..]
  exact h.mono fun r p => ⟨_, rfl, p⟩
variable {w : Whole Γ} (I : Noted rs N mv w)
include I
theorem lines_start (hρ : ρ.Ok) (j t) : Fine (good Has En) any (fun r => Noted (if r.1 = true then rs ++ [(j, t)] else rs) N mv r.2)
    (Named.lines (F := F) Φ ρ L s (.inl (.start j t)) w) := by
  obtain ⟨rfl, i₂, rfl, i₄⟩ := I
  refine Fine.map ((carried_run (start_run i₄ hρ j t)).mono ?_)
  rintro ⟨_, u⟩ ⟨m, rfl, h₁, h₂⟩
  cases m <;> exact ⟨rfl, i₂, h₁, h₂⟩
theorem lines_begin (c ns) : Fine (good Has En) any (fun r => Noted rs (if (r.1 : Option _).isSome then update N c (some ns) else N) mv r.2)
    (Named.lines (F := F) Φ ρ L s (.inl (.begin c ns)) w) := by
  obtain ⟨rfl, i₂, rfl, i₄⟩ := I
  refine Fine.map ((carried_run (begin_run i₄ c ns)).mono ?_)
  rintro ⟨_, u⟩ ⟨m, rfl, ⟨h₁, h₂⟩, h₃⟩
  cases m with
  | none => exact ⟨rfl, i₂, h₁, h₂⟩
  | some m =>
    refine ⟨rfl, fun y e => ?_, h₁, h₂⟩
    rcases List.mem_cons.1 e with rfl | e
    · exact update_self ..
    · exact (update_of_ne (fun x => by cases (x ▸ i₂ y e).symm.trans (h₃ rfl)) ..).trans (i₂ y e)
theorem lines_other (x : Move F Γ ⊕ Small Γ) (hx : match x with | .inl (.G _) | .inl (.key ..) | .inr _ => True | _ => False) :
    Fine (good Has En) any (fun r => Noted rs N mv r.2) (Named.lines (F := F) Φ ρ L s x w) := by
  obtain ⟨rfl, i₂, rfl, i₄⟩ := I
  rcases x with (_ | _ | _ | _ | _ | x | ⟨n, i, j, k⟩) | y <;> first | exact hx.elim | skip
  · refine Fine.map ((carried_run (P := fun r => r.1.2 = w.2.1 ∧ r.2.1 = w.2.2.1) (code_run (Has := Has) (P := fun r : _ × Desk G => r.2 = w.2.1)
      (by exact ⟨trivial, fun _ _ => rfl⟩) _)).mono ?_)
    rintro ⟨_, u⟩ ⟨m, rfl, h₁, h₂⟩
    exact ⟨rfl, i₂, congrArg _ h₁, (show u.2.1 = _ from h₂) ▸ i₄⟩
  · refine Fine.map ((carried_run (P := fun r => r.1.2 = w.2.1 ∧ r.2.1 = w.2.2.1) (code_run (Has := Has) (P := fun r : _ × Desk G => r.2 = w.2.1)
      (by exact ⟨trivial, fun _ _ => rfl⟩) _)).mono ?_)
    rintro ⟨_, u⟩ ⟨m, rfl, h₁, h₂⟩
    exact ⟨rfl, i₂, congrArg _ h₁, (show u.2.1 = _ from h₂) ▸ i₄⟩
  · exact fun _ => ⟨rfl, i₂, rfl, i₄⟩
theorem lines_idle {c} (m : c ∉ mv) (v tags) : Fine (·.isRight) any (· = (none, w)) (Named.lines (F := F) Φ ρ L s (.inl (.pass c v tags)) w) := by
  obtain ⟨rfl, i₂, rfl, i₄⟩ := I
  refine Fine.map ((carried_run (idle_run i₄ m v tags)).mono ?_)
  rintro ⟨_, u, u'⟩ ⟨m, rfl, ⟨⟩⟩; rfl
variable {c : ℕ} (H : ∀ y ∈ rs[c]?, ∀ ns ∈ N c, ∀ j ∈ (y.2.old ∪ y.2.new).erase y.1, j ∉ G.C → Has y.1 (keyFor (y.2, ns) y.1 j))
include H
theorem lines_pass (v tags) (m : c ∈ mv) (en : ∀ y ∈ rs[c]?, (honest y.2.old).head? = some y.1 → En v y.2) :
    Fine (good Has En) any (fun r => Noted rs N mv r.2) (Named.lines (F := F) Φ ρ L s (.inl (.pass c v tags)) w) := by
  obtain ⟨rfl, i₂, rfl, i₄⟩ := I
  refine Fine.map ((carried_run (pass_run i₄ H v tags m en)).mono ?_)
  rintro ⟨_, u⟩ ⟨m, rfl, h₁, h₂⟩
  exact ⟨rfl, i₂, h₁, h₂⟩
theorem lines_reply (r held sum tags) : Fine (good Has En) any (fun u => Noted rs N (if (u.1 : Option _).isSome then insert c mv else mv) u.2)
    (Named.lines (F := F) Φ ρ L s (.inl (.reply c r held sum tags)) w) := by
  obtain ⟨rfl, i₂, rfl, i₄⟩ := I
  have go (held) (b : Book Γ) (e : b.runs = w.1.runs) (e' : ∀ y ∈ b.ready, y ∈ w.1.ready) : Fine (good Has En) any
      (fun u => Noted w.1.runs w.2.1.nonces (if (u.1.1 : Option _).isSome then insert c mv else mv) (u.1.2, u.2))
      (((·, b) <$> Named.pass (F := F) (.reply c r held sum tags)).serve (Named.carried ρ L s) w.2) := by
    refine (carried_run (reply_run i₄ H r held sum tags)).mono ?_
    rintro ⟨_, u⟩ ⟨m, rfl, h₁, h₂⟩
    exact ⟨e, fun y m => i₂ y (e' y m), h₁, h₂⟩
  refine Fine.map ?_
  simp only [Named.padding]
  split
  swap; · exact go _ _ rfl fun _ => id
  rename_i i t ns x e₁ e₂
  split_ifs
  swap; · exact go _ _ rfl fun _ => id
  rw [serve_seq]
  have n : w.2.1.nonces c = some ns := by
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 e₂
    exact i₂ (c, ns, x) (by simp [e])
  refine Fine.bind (Fine.serve (ok := Sum.elim (fun _ => False) fun y => good Has En (.inr y)) (may := any) (P := fun _ => True) (I := (· = w.2)) ?_
    (Fine.map (Fine.mapM fun j m => Fine.map (.ite (fun _ => by trivial) fun o => ?_))) rfl) fun u h => ?_
  · rintro (_ | y) _ o rfl
    exacts [o.elim, ⟨o, fun _ _ => ⟨trivial, rfl⟩⟩]
  · have := H _ e₁ ns n j (erase_subset_erase _ subset_union_left ((mem_sort _).1 m)) o
    refine ⟨⟨i, rfl, ?_⟩, fun _ _ => trivial⟩
    show Has i (keyOf (t, ns) (min i j) (max i j), min i j, max i j)
    rcases le_total i j with l | l
    · simpa only [keyFor, min_eq_left l, max_eq_right l] using this
    · rw [keyFor, keyOf_comm] at this; simpa only [min_eq_right l, max_eq_left l] using this
  · rw [h.2]; exact go _ _ rfl fun _ m => (List.mem_filter.1 m).1
end MoulinBlock.EngineWire.Keyed
