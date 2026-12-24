import Block.Active.Statement.EngineApart
import Block.Active.Proof.Wire.Whole
import Block.Active.Proof.Wire.Pads
/-! # The names of readers change nothing else -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

section
variable {Q Q' Q₂ ι σ : Type} {R : Q → Type} {R' : Q' → Type} {R₂ : Q₂ → Type}
theorem via_list (g : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R β) (l : List ι) : (l.mapM f).via g = l.mapM fun j => (f j).via g := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem serve_list {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h₂ : (x : Q₂) → σ → Prog Q' R' (R₂ x × σ)} {f : ι → Prog Q R β}
    {f₂ : ι → Prog Q₂ R₂ β} (e : ∀ j z, (f j).serve h z = (f₂ j).serve h₂ z) (l : List ι) (z) :
    (l.mapM f).serve h z = (l.mapM f₂).serve h₂ z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih => simp only [List.mapM_cons, serve_seq, serve_pure, e, ih]
theorem calls_mem {o : Q → Bool} {f : ι → Prog Q R β} {l : List ι} (h : ∀ j ∈ l, (f j).Calls o 0) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    rw [List.mapM_cons]
    exact (h j (.head _)).bind_le (fun _ => (ih fun k m => h k (.tail _ m)).bind_le (fun _ => .pure _ 0) le_rfl) le_rfl
/-- Each stream is read under the handle of its input. -/
theorem primitives_handle (g : Handle G × In G → Prog Q R (Γ.Tag × Dealt)) (x : Prim Γ) (z) :
    (primitives x z).via (fun y => g (handle y.2, y.2)) = (primitives x z).via g := by
  have one (k : Named Γ) (i j y) : (stream k i j y).via (fun y => g (handle y.2, y.2)) = (stream k i j y).via g := by
    unfold stream; split_ifs <;> rfl
  cases x <;> simp only [primitives, via_map, via_list, one, via_sample, via_pure]
end

variable (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G)
def forget : (y : Top F ⊕ Read G) → Lines F Γ (Two (Top.Reply F) (fun _ => Wide.Ans Γ) y)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.2.handle, Γ.flat y.2)) .ret
theorem ground_forget (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z : Held Γ) : (Named.ground ρ s x z).via forget = ground ρ s x z := by
  have prim (x : Prim Γ) : ((primitives x z.2.1).via fun y => (.ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)).via forget =
      (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 := by
    rw [via_via, ← primitives_handle (g := fun y => (.ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 : Lines F Γ _))]; rfl
  rcases x with (x | x) | y
  · rw [Named.ground, via_map, via_via]; rfl
  · cases x with
    | toss x => rw [Named.ground, via_map, closed_via]; rfl
    | _ => exact (via_map ..).trans (congrArg _ (prim _))
  · rfl
theorem lines_forget (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : (Named.lines Φ ρ L s x w).via forget = lines Φ ρ L s x w := by
  let H (y : (Move F Γ ⊕ Small Γ) ⊕ Read G) (z : Desk G × Held Γ) := (Named.carried ρ L s y z).via forget
  have move (y z) : H (.inl y) z = carried ρ L s (.inl y) z := by
    simp only [H, Named.carried, carried, via_map, via_serve, ground_forget]
  have ps (y : Move F Γ) (z) : (Named.pass y).serve H z = ((pass y).via fun
      | .inl y => (.ask (.inl (.inl y)) .ret : Prog _ (Two (Asking F Γ) fun _ : Handle G × PadInput G => Pad) _)
      | .inr y => .ask (.inr y) .ret).serve (carried ρ L s) z := (serve_call ..).trans ((move _ z).trans (serve_call ..).symm)
  rw [Named.lines, lines, via_map, via_serve]
  refine congrArg _ ?_
  show (Named.padding Φ x w.1).serve H w.2 = _
  rcases x with x | y
  swap; · exact congrArg (Prog.bind · _) (move (.inr y) w.2)
  cases x with
  | reply c r held sum tags =>
    simp only [Named.padding, paddingParts, padding]
    rcases w.1.runs[c]? with _ | ⟨i, t⟩
    · simp only [via_map, serve_map, ps]; rfl
    rcases w.1.ready.lookup c with _ | ⟨ns, x⟩
    · simp only [via_map, serve_map, ps]; rfl
    dsimp only
    split_ifs
    swap; · simp only [via_map, serve_map, ps]; rfl
    simp only [via_bind, via_map, serve_seq, serve_map, ps, Named.zeroShare, zeroShare, via_list]
    refine congrArg (fun p => (_ <$> p) >>= _) (serve_list (fun j z => ?_) _ _)
    generalize (t, [bare { r with nonces := ns }]) = d
    have e : keyOf (nameOf d) (min i j) (max i j) = keyOf (nameOf d) i j ∧ Γ.marked (min i j) (max i j) d = Γ.marked i j d := by
      rcases le_total i j with c | c
      · rw [min_eq_left c, max_eq_right c]; exact ⟨rfl, rfl⟩
      · rw [min_eq_right c, max_eq_left c]; exact ⟨keyOf_comm .., marked_comm ..⟩
    by_cases c : j ∈ G.C
    · simp only [if_pos c, Plain.handle, Suite.flat, e.1, e.2]; rfl
    · rw [if_neg c, if_neg c]
      exact congrArg (fun a => (Prog.ask (.inr a) fun y => .ret (if i < j then y.2 else -y.2, z) : Lines F Γ _))
        (show (Plain.handle (.inr (min i j, max i j, d)), Γ.flat (.inr (min i j, max i j, d))) =
          ((keyOf (nameOf d) i j, min i j, max i j), .inr (min i j, max i j, chain (Γ.hash ∘ .inl) (nameOf d) (Γ.marked i j d).2)) by
          simp only [Plain.handle, Suite.flat, e.1, e.2])
  | _ => simp only [Named.padding, paddingParts, padding, via_map, serve_map, ps]; rfl

/-- A stream whose reader is no party of its handle. -/
def misread {O : Type} : O ⊕ Read G → Bool := Sum.elim (fun _ => false) fun y => let h := y.2.handle
  decide ¬ (h.2.1 < h.2.2 ∧ (y.1 = some h.2.1 ∨ y.1 = some h.2.2))
/-- A primitive between a party and itself. -/
def toSelf : Prim Γ → Bool | .tag _ i j .. | .test _ i j .. | .encrypt _ i j _ => i = j | _ => false
theorem fits {i j : Party G} (h : i ≠ j) : min i j < max i j ∧ (some i = some (min i j) ∨ some i = some (max i j)) := by
  rcases lt_or_gt_of_ne h with c | c
  · rw [min_eq_left c.le, max_eq_right c.le]; exact ⟨c, .inl rfl⟩
  · rw [min_eq_right c.le, max_eq_left c.le]; exact ⟨c, .inr rfl⟩
theorem self_wire (W₀) (x : Move F Γ) (w : Desk G) : (wire L W₀ x w).Calls (onPrim toSelf) 0 := by
  have pr (x : Prim Γ) (h : toSelf x = false) : (prim (F := F) x).Calls (onPrim toSelf) 0 := ⟨by simp [onPrim, h], fun _ => trivial⟩
  have ne {S : Finset (Party G)} {i j} (h : j ∈ (S.erase i).sort (· ≤ ·)) : j ≠ i := ne_of_mem_erase ((mem_sort _).1 h)
  have tests (i e d x tags) : (tested (F := F) (Γ := Γ) i e d x tags).Calls (onPrim toSelf) 0 := by
    unfold tested; exact Prog.Calls.map (calls_mem fun j h => pr _ (by simp [toSelf, ne h]))
  have hears (i d r sum tags e) : (hear (F := F) (Γ := Γ) i d r sum tags e).Calls (onPrim toSelf) 0 := by
    cases e with
    | none => trivial
    | some e =>
      refine (tests ..).bind (b := 0) fun ok => .ite (.ite ((pr _ rfl).bind (b := 0) fun v => ?_) ?_) trivial
      · cases v with
        | none => trivial
        | some v => exact .ite ((pr _ rfl).bind (b := 0) fun _ => trivial) trivial
      · exact .ite ((pr _ rfl).bind (b := 0) fun _ => trivial) trivial
  have emits (i d) (m : Said G) : (emit (F := F) (Γ := Γ) i d m).Calls (onPrim toSelf) 0 := by
    obtain ⟨body, _ | e, dealing⟩ := m
    · trivial
    have tail (x : List ℕ) {k : List Γ.Tag → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (onPrim toSelf) 0) : Prog.Calls (onPrim toSelf)
        ((((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·)).mapM (fun j => prim (.tag e i j d x)) >>= k) 0 :=
      Prog.Calls.bind (a := 0) (b := 0) (calls_mem fun j h => pr _ (by simp [toSelf, (ne h).symm])) hk
    have last {k : List Dealt → Code F Γ (Message Γ)} (hk : ∀ y, (k y).Calls (onPrim toSelf) 0) : Prog.Calls (onPrim toSelf)
        (((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (dealing j))) >>= k) 0 :=
      Prog.Calls.bind (a := 0) (b := 0) (calls_mem fun j h => pr _ (by simp [toSelf, (ne h).symm])) hk
    refine .ite ((pr _ rfl).map.bind (b := 0) fun x => ?_) ?_
    all_goals exact tail _ fun _ => .ite (last fun _ => trivial) trivial
  cases x with
  | base x => exact (calls_op ..).map
  | G x => exact (pr _ rfl).map
  | key n i j k => exact (pr _ rfl).map
  | start j t =>
    refine Prog.Calls.bind (p := op .look) (a := 0) (calls_op _ 0) (b := 0) fun l => ?_
    generalize w.matrices L W₀ t = y
    cases y with
    | none => trivial
    | some W => exact .ite ((calls_op ..).bind (a := 0) (b := 0) fun m => by cases m <;> trivial) trivial
  | begin k ns =>
    refine Prog.Calls.bind (p := op .look) (a := 0) (calls_op _ 0) (b := 0) fun l => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    · exact .ite (Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.map (calls_mem fun e _ => .ite (pr _ rfl).map trivial)) fun _ => trivial) trivial
  | reply k r held sum tags =>
    refine Prog.Calls.bind (p := op .look) (a := 0) (calls_op _ 0) (b := 0) fun l => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    generalize w.nonces k = y
    rcases y with _ | ns
    · trivial
    refine .ite ((hears ..).bind (b := 0) fun y => ?_) trivial
    rcases y with _ | ⟨v, y⟩
    · trivial
    refine (calls_op _ 0).bind (b := 0) fun m => ?_
    cases m with
    | none => trivial
    | some m => exact (emits ..).bind (b := 0) fun _ => trivial
  | pass k v tags =>
    refine Prog.Calls.bind (p := op .look) (a := 0) (calls_op _ 0) (b := 0) fun l => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, e⟩
    · trivial
    exact .ite ((tests ..).bind (b := 0) fun _ => .ite (calls_op ..).map trivial) trivial
theorem misread_ground (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (z : Held Γ) :
    (Named.ground ρ s x z).Calls misread (1 * (Sum.elim (onPrim toSelf) (fun _ => false) x).toNat) := by
  have one (o : Option (Party G)) (k : Named Γ) (i j y m) (h : (misread (O := Top F) (.inr (o, .inl y))).toNat ≤ m) :
      ((stream k i j y).via fun y => (.ask (.inr (o, .inl y.2)) fun r => .ret r.1 : Named.Lines F Γ _)).Calls misread m := by
    unfold stream; split_ifs
    exacts [trivial, ⟨h, fun _ => trivial⟩]
  have ok {i j : Party G} {y : In G} {b : Bool} (hb : b = false → i ≠ j) (h : (handle y).2 = (min i j, max i j)) :
      (misread (O := Top F) (.inr (some i, .inl y))).toNat ≤ 1 * b.toNat := by
    cases b
    · simp only [misread, Sum.elim_inr, Plain.handle, h, fits (hb rfl), not_true, decide_false]; rfl
    · exact Bool.toNat_le _
  rcases x with (x | x) | y
  · exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
  · cases x with
    | toss x => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
    | tag e i j d x => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one _ _ _ _ _ _ (ok (by simp [onPrim, toSelf]) rfl)))
    | test e j i d x t =>
      exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one _ _ _ _ _ _ (ok (j := j) (by simp [onPrim, toSelf, eq_comm])
        (by rw [min_comm, max_comm]; rfl))))
    | encrypt n i j m => exact Prog.Calls.map (via_map .. ▸ Prog.Calls.map (one _ _ _ _ _ _ (ok (by simp [onPrim, toSelf]) rfl)))
    | receive n i sum =>
      refine Prog.Calls.map ?_
      simp only [primitives, via_map, via_list]
      exact Prog.Calls.map (calls_mem fun j h => Prog.Calls.map (one _ _ _ _ _ _ (ok (j := j) (b := false)
        (fun _ => (ne_of_mem_erase ((mem_sort _).1 h)).symm) (by rw [min_comm, max_comm]; rfl))))
    | key => trivial
  · exact fun _ => trivial
/-- The layer of pads reads for a party and one of its peers. -/
theorem misread_padding (x : Move F Γ ⊕ Small Γ) (b : Book Γ) : (Named.padding Φ x b).Calls misread 0 := by
  have ps (y : Move F Γ) : (Named.pass y).Calls misread 0 := ⟨le_rfl, fun _ => trivial⟩
  rcases x with x | y
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | reply c r held sum tags =>
    simp only [Named.padding]
    split
    · refine .ite (Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.map (calls_mem fun j h => Prog.Calls.map ?_)) fun _ => (ps _).map) (ps _).map
      split_ifs
      · trivial
      · refine ⟨?_, fun _ => trivial⟩
        simp only [misread, Sum.elim_inr, Plain.handle, fits (ne_of_mem_erase ((mem_sort _).1 h)).symm, not_true, decide_false]; rfl
    · exact (ps _).map
  | _ => exact (ps _).map
theorem forgets : Forgets := fun G F Γ Φ ρ L s x w => by
  refine ⟨.trans (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)) (lines_forget Φ ρ L s x w), ?_⟩
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (o' := misread) (fun y z => ?_) (misread_padding Φ x w.1) _)
  rcases y with y | y
  swap; · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (misread_ground ρ s) ?_ _)
  rcases y with y | y
  · exact Prog.Calls.via (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (self_wire L _ y z.1)
  · exact ⟨le_rfl, fun _ => trivial⟩
end MoulinBlock.EngineWire
