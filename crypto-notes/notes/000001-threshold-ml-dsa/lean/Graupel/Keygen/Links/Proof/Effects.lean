import MoulinUnaided.Statement.EngineApart
import MoulinUnaided.Proof.Active.EngineRuns
/-! # What one move of the engine's network does to the named keys, the nonces and the runs -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Effects
open Common Common.Prog Common.Channels Moulin.Engine MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Apart Classical Finset Function
variable {G : Setup} {β γ : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (s : Crs G)

/-! ## The runs -/
/-- Run b follows a, and o tells whether it sent a message. -/
def Follows (a b : Run G) (o : Prop) : Prop :=
  b.party = a.party ∧ b.dg = a.dg ∧ (b.wait.isSome ∨ ¬ o → b.kept = a.kept) ∧ (¬ o → b.wait = none)
theorem settle (l : List (Run G)) (c : ℕ) (a : Run G) (p : Steps G (Kept G)) :
    Leaves (fun r => ∃ b, r.2.runs = l.set c b ∧ Follows a b r.1.isSome) (ofCoins (World.settle (F := F) (real ρ s) ⟨l, [], [], []⟩ c a p)) := by
  rw [World.settle, ofCoins_seq]
  refine leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) ?_
  rintro ((_ | kept) | ⟨m, f⟩) -
  · exact ⟨_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · show ∃ b, _
    rw [if_neg (show ¬ (real (F := F) ρ s).stops a kept from id)]
    exact ⟨_, rfl, rfl, rfl, by simp, fun _ => rfl⟩
  · exact ⟨_, rfl, rfl, rfl, fun _ => rfl, by simp⟩
theorem start (j t W) (h : Parties G) : Leaves (fun r => r.1 = none ∧ r.2.runs = h.runs ∨
    r.1.isSome ∧ ∃ a, r.2.runs = h.runs ++ [a] ∧ a.party = j ∧ a.dg = (t, []) ∧ a.kept = none)
      (ofCoins (parties (F := F) ρ s (.start j t W) h)) := by
  rw [parties, Parties.run, ofCoins_fmap, answer]
  refine leaves_map (iteInduction (motive := fun p => Leaves _ (ofCoins p)) (fun c => ?_) fun _ => Or.inl ⟨rfl, rfl⟩)
  rw [ofCoins_seq]
  refine leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) ?_
  rintro (x | _) -
  swap; · exact Or.inl ⟨rfl, rfl⟩
  have key (p : Steps G (Kept G)) (e : ∃ m f, p.run = .ask (.send m) f) (a : Run G) :
      Leaves (fun r => r.1.isSome ∧ ∃ b, r.2.runs = h.runs ++ [b] ∧ b.party = a.party ∧ b.dg = a.dg ∧ b.kept = a.kept)
        (ofCoins (World.settle (F := F) (real ρ s) ⟨h.runs ++ [a], [], [], []⟩ h.runs.length a p)) := by
    obtain ⟨m, f, e⟩ := e
    rw [World.settle, e]
    exact ⟨rfl, { a with wait := some (m.echo, f), first := if a.dg.2 = [] then m.body.ring else a.first }, by simp, rfl, rfl, rfl⟩
  refine leaves_mono (key _ ?_ ⟨j, (t, []), x, 0, none, 0, none, none⟩) fun r q => .inr ⟨by simpa using q.1, q.2⟩
  split_ifs
  exacts [(sends_first _ j).1 x, (sends_first _ j).1 x, (sends_first (scene ρ s t) j).2 _]
theorem step (c r held v y) (h : Parties G) : Leaves (fun u => u.1 = none ∧ u.2.runs = h.runs ∨ ∃ a ∈ h.runs[c]?, a.wait.isSome ∧
    ∃ b, u.2.runs = h.runs.set c b ∧ Follows { a with dg := (a.dg.1, r :: a.dg.2) } b u.1.isSome)
      (ofCoins (parties (F := F) ρ s (.step c r held v y) h)) := by
  by_cases o : ∀ a ∈ h.runs[c]?, a.wait = none
  · rw [step_idle o]; exact .inl ⟨rfl, rfl⟩
  push Not at o
  obtain ⟨a, ha, hw⟩ := o
  obtain ⟨⟨e, f⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
  simp only [parties, Option.mem_def.1 ha, hw, Parties.run]
  rw [ofCoins_fmap]
  exact leaves_map (leaves_mono (settle ρ s h.runs c _ _) fun u ⟨b, h1, h2⟩ => .inr ⟨a, rfl, by simp [hw], b, h1, by simpa [Follows] using h2⟩)

/-! ## The channel code -/
abbrev code (x : Op F ⊕ Prim Γ) (z : Held Γ) := Named.ground ρ s (.inl x) z
/-- The program changes neither the parties nor the named keys. -/
structure Quiet (p : Code F Γ β) : Prop where
  keeps (z) : Leaves (fun r => r.2.1 = z.1 ∧ r.2.2.1.1 = z.2.1.1) (p.serve (code ρ s) z)
variable {ρ s}
theorem Quiet.pure (a : β) : Quiet ρ s (pure a : Code F Γ β) := ⟨fun _ => ⟨rfl, rfl⟩⟩
theorem Quiet.bind {p : Code F Γ β} {f : β → Code F Γ γ} (h : Quiet ρ s p) (k : ∀ a, Quiet ρ s (f a)) : Quiet ρ s (p >>= f) := ⟨fun z => by
  rw [serve_seq]; exact leaves_bind (h.keeps z) fun r e => leaves_mono ((k r.1).keeps r.2) fun _ e' => ⟨e'.1.trans e.1, e'.2.trans e.2⟩⟩
theorem Quiet.map {p : Code F Γ β} (f : β → γ) (h : Quiet ρ s p) : Quiet ρ s (f <$> p) := h.bind fun _ => .pure _
theorem Quiet.ite {p q : Code F Γ β} {c : Prop} {_ : Decidable c} (h : Quiet ρ s p) (k : Quiet ρ s q) : Quiet ρ s (if c then p else q) := by
  split_ifs <;> assumption
theorem Quiet.mapM {ι : Type} {f : ι → Code F Γ β} (h : ∀ y, Quiet ρ s (f y)) (l : List ι) : Quiet ρ s (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons y l ih => rw [List.mapM_cons]; exact (h y).bind fun _ => ih.bind fun _ => .pure _
theorem serve_prim (x : Prim Γ) (z) : (prim x : Code F Γ _).serve (code ρ s) z = code ρ s (.inr x) z := serve_call ..
theorem serve_op (x : Op F) (z : Held Γ) : (op x : Code F Γ _).serve (code ρ s) z =
    (fun r => (r.1, r.2, z.2)) <$> (ofCoins (parties ρ s x z.1)).via fun y => .ask (.inl y) .ret := serve_call ..
theorem Quiet.prim (x : Prim Γ) (h : (x matches .key ..) = false := by rfl) : Quiet (F := F) ρ s (prim x) := ⟨fun z => by
  rw [serve_prim]
  cases x with
  | key => cases h
  | toss => exact leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)
  | _ => exact leaves_map (leaves_via (leaves_map (leaves_all _ fun _ => ⟨rfl, rfl⟩)) _)⟩
theorem quiet_tested (i e d x tags) : Quiet (F := F) (Γ := Γ) ρ s (tested i e d x tags) := .map _ (.mapM (fun _ => by exact .prim _) _)
theorem quiet_hear (i d r sum tags e) : Quiet (F := F) (Γ := Γ) ρ s (hear i d r sum tags e) := by
  rcases e with _ | e
  · exact .pure _
  rw [hear]
  refine (quiet_tested ..).bind fun _ => .ite (.ite (.bind (.prim _) ?_) (.bind (.pure _) ?_)) (.pure _) <;> rintro (_ | v)
  all_goals first | exact .pure _ | exact .ite (.bind (.prim _) fun _ => .pure _) (.bind (.pure _) fun _ => .pure _)
theorem quiet_emit (i d m) : Quiet (F := F) (Γ := Γ) ρ s (emit i d m) := by
  unfold emit
  rcases m.echo with _ | e
  · exact .pure _
  refine .ite (.bind (.map _ (.prim _)) fun _ => ?_) (.bind (.pure _) fun _ => ?_) <;> exact .bind (.mapM (fun _ => by exact .prim _) _) fun _ =>
    .ite (.bind (.mapM (fun _ => by exact .prim _) _) fun _ => .pure _) (.bind (.pure _) fun _ => .pure _)
theorem look (f : _ → Code F Γ β) (z : Held Γ) : (op .look >>= f).serve (code ρ s) z =
    (f (z.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)))).serve (code ρ s) z := by
  rw [serve_seq, serve_op]; rfl
theorem leaves_op {x : Op F} {z : Held Γ} {P} (h : Leaves P (ofCoins (parties ρ s x z.1))) :
    Leaves (fun r => P (r.1, r.2.1) ∧ r.2.2 = z.2) ((op x : Code F Γ _).serve (code ρ s) z) := by
  rw [serve_op]; exact leaves_map (leaves_via (leaves_mono h fun _ q => ⟨q, rfl⟩) _)

/-! ## One move -/
/-- The named keys, the nonces and the runs. -/
abbrev Sight (Γ : Suite G) := Named Γ × (ℕ → Option (Party G → ℕ ⊕ ℕ)) × List (Run G)
def sight (z : Desk G × Held Γ) : Sight Γ := (z.2.2.1.1, z.1.nonces, z.2.1.runs)
variable (Γ) in
/-- The reply as it enters the digest of party i, whose digest is d. -/
def filled (i : Party G) (d : Digest G) (ns : Party G → ℕ ⊕ ℕ) (r : Common G) : Common G :=
  let r := { r with nonces := if d.2 = [] then ns else r.nonces }
  if i ∈ d.1.old then Γ.fill d.1 (bare r) else r
theorem filled_nonces {i : Party G} {d : Digest G} (h : d.2 = []) (ns r) : (filled Γ i d ns r).nonces = ns := by
  unfold filled; dsimp only; rw [if_pos h]; split_ifs <;> rfl
def Effect : (x : Move F Γ) → Sight Γ → x.Reply → Sight Γ → Prop
  | .start j t, v, r, v' => r = false ∧ v' = v ∨
      r = true ∧ ∃ a, v' = (v.1, v.2.1, v.2.2 ++ [a]) ∧ a.party = j ∧ a.dg = (t, []) ∧ a.kept = none
  | .begin c ns, v, r, v' => r = none ∧ v' = v ∨ r.isSome ∧ v.2.1 c = none ∧ v' = (v.1, update v.2.1 c (some ns), v.2.2)
  | .key n i j k, v, _, v' => v' = (v.1.set n i j k, v.2)
  | .reply c r .., v, m, v' => m = none ∧ v' = v ∨ ∃ a ∈ v.2.2[c]?, ∃ ns ∈ v.2.1 c, a.wait.isSome ∧ ∃ b, v' = (v.1, v.2.1, v.2.2.set c b) ∧
      Follows { a with dg := (a.dg.1, filled Γ a.party a.dg ns r :: a.dg.2) } b m.isSome
  | _, v, _, v' => v' = v
theorem sight_eq {D D' : Desk G} {z z' : Held Γ} {l} (n : D'.nonces = D.nonces) (k : z'.2.1.1 = z.2.1.1) (r : z'.1.runs = l) :
    sight (D', z') = ((sight (D, z)).1, (sight (D, z)).2.1, l) := by simp only [sight, n, k, r]
theorem wire_effect (x : Move F Γ) (D : Desk G) (z : Held Γ) :
    Leaves (fun r => Effect x (sight (D, z)) r.1.1 (sight (r.1.2, r.2))) ((wire L s.W x D).serve (code ρ s) z) := by
  cases x with
  | base x =>
    rw [wire, serve_map]
    exact leaves_map (leaves_mono (leaves_op (leaves_base x _)) fun r q => sight_eq rfl (by rw [q.2]) q.1)
  | G x =>
    rw [wire, serve_map]
    exact leaves_map (leaves_mono ((Quiet.prim (.toss (.G x))).keeps z) fun r q => sight_eq rfl q.2 (by rw [q.1]))
  | key n i j k => rw [wire, serve_map, serve_prim]; exact rfl
  | start j t =>
    rw [wire, look]
    rcases D.matrices L s.W t with _ | W
    · exact .inl ⟨rfl, rfl⟩
    dsimp only
    split_ifs
    swap; · exact .inl ⟨rfl, rfl⟩
    rw [serve_seq]
    refine leaves_bind (leaves_op (start ρ s j t W _)) ?_
    rintro ⟨_ | m, z'⟩ ⟨⟨e, h⟩ | ⟨e, a, h, q⟩, k⟩ <;> cases e
    exacts [.inl ⟨rfl, sight_eq rfl (by rw [show z'.2 = _ from k]) h⟩, .inr ⟨rfl, a, sight_eq rfl (by rw [show z'.2 = _ from k]) h, q⟩]
  | begin c ns =>
    rw [wire, look, List.getElem?_map]
    rcases z.1.runs[c]? with _ | a
    · exact .inl ⟨rfl, rfl⟩
    dsimp only [Option.map_some]
    split_ifs with h
    swap; · exact .inl ⟨rfl, rfl⟩
    rw [serve_seq]
    refine leaves_bind ((Quiet.map _ (.mapM (fun _ => by exact .ite (.map _ (.prim _)) (.pure _)) _)).keeps z) fun r q => ?_
    exact .inr ⟨rfl, h.1, by simp only [sight, q.1, q.2]⟩
  | pass c v tags =>
    rw [wire, look, List.getElem?_map]
    rcases z.1.runs[c]? with _ | a
    · exact rfl
    dsimp only [Option.map_some]
    split_ifs
    swap; · exact rfl
    rw [serve_seq]
    refine leaves_bind ((quiet_tested ..).keeps z) fun r q => ?_
    split_ifs
    swap; · exact sight_eq rfl q.2 (by rw [q.1])
    rw [serve_map]
    exact leaves_map (leaves_mono (leaves_op (leaves_pass c v _)) fun u p => sight_eq rfl (by rw [p.2, q.2]) (p.1.trans (by rw [q.1])))
  | reply c r held sum tags =>
    rw [wire, look, List.getElem?_map]
    rcases ha : z.1.runs[c]? with _ | a
    · exact .inl ⟨rfl, rfl⟩
    rcases hn : D.nonces c with _ | ns
    · exact .inl ⟨rfl, rfl⟩
    dsimp only [Option.map_some]
    refine iteInduction (motive := fun p => Leaves _ (Prog.serve _ p z)) (fun _ => ?_) fun _ => .inl ⟨rfl, rfl⟩
    rw [serve_seq]
    refine leaves_bind ((quiet_hear ..).keeps z) ?_
    rintro ⟨_ | ⟨v, y⟩, z₁⟩ ⟨q₁, q₂⟩
    · exact .inl ⟨rfl, sight_eq rfl q₂ (by rw [show z₁.1 = _ from q₁])⟩
    dsimp only at q₁ q₂ ⊢
    generalize hD : @ite (Desk G) _ (_) _ D = D'
    have n : D'.nonces = D.nonces := by subst hD; split_ifs; exacts [by cases a.dg.1.to <;> rfl, rfl]
    rw [serve_seq]
    refine leaves_bind (leaves_op (step ρ s c _ held v.1 y _)) ?_
    rw [q₁]
    rintro ⟨_ | m, z₂⟩ ⟨⟨e, h⟩ | ⟨a', e, hw, b, h, q⟩, k⟩
    · exact .inl ⟨rfl, sight_eq n (by rw [show z₂.2 = _ from k, q₂]) h⟩
    · cases ha.symm.trans e
      exact .inr ⟨a, ha, ns, hn, hw, b, sight_eq n (by rw [show z₂.2 = _ from k, q₂]) h, q⟩
    · cases e
    cases ha.symm.trans e
    dsimp only
    rw [serve_seq]
    exact leaves_bind ((quiet_emit ..).keeps z₂) fun u p =>
      .inr ⟨a, ha, ns, hn, hw, b, sight_eq n (by rw [p.2, show z₂.2 = _ from k, q₂]) (by rw [p.1]; exact h), q⟩
theorem pass_effect (x : Move F Γ) (z) :
    Leaves (fun r => Effect x (sight z) r.1 (sight r.2)) ((Named.pass x).serve (Named.carried ρ L s) z) := by
  have : (fun (x : Op F ⊕ Prim Γ) z => (Prog.ask (Sum.inl x) .ret : Prog _ (Asked F Γ) _).serve (Named.ground ρ s) z) = code ρ s :=
    funext₂ fun _ _ => serve_call ..
  refine Eq.mpr (congrArg _ (serve_call ..)) (leaves_map ?_)
  rw [wiring, serve_via, this]
  exact wire_effect L x z.1 z.2
variable (Φ : Wider Γ)
theorem share_still (k i d z) : Leaves (·.2 = z) ((Named.zeroShare (F := F) Φ k i d).serve (Named.carried ρ L s) z) := by
  rw [Named.zeroShare, serve_map]
  refine leaves_map ?_
  induction (d.1.old.erase i).sort (· ≤ ·) with
  | nil => exact rfl
  | cons j l ih =>
    rw [List.mapM_cons, serve_seq]
    refine leaves_bind (P := (·.2 = z)) ?_ ?_
    · rw [serve_map]; split_ifs <;> first | exact rfl | exact fun _ => rfl
    rintro ⟨y, _⟩ rfl
    rw [serve_seq]
    exact leaves_bind ih fun _ => id
theorem lines_effect (x : Move F Γ) (w : Whole Γ) :
    Leaves (fun r => Effect x (sight w.2) r.1 (sight r.2.2)) (Named.lines Φ ρ L s (.inl x) w) := by
  have p := pass_effect (ρ := ρ) (s := s) L x w.2
  refine leaves_map ?_
  cases x with
  | reply c r held sum tags =>
    rw [Named.padding]
    split
    split_ifs
    · rw [serve_seq]
      refine leaves_bind (share_still L Φ ..) ?_
      rintro ⟨y, _⟩ rfl
      rw [serve_map]
      exact leaves_map (pass_effect L (.reply c r (cells y) sum tags) _)
    all_goals rw [serve_map]; exact leaves_map p
  | _ => rw [Named.padding, serve_map]; exact leaves_map p
theorem lines_small (y : Small Γ) (w : Whole Γ) : Leaves (fun r => sight r.2.2 = sight w.2) (Named.lines (F := F) Φ ρ L s (.inr y) w) :=
  fun _ => rfl
end Graupel.Keygen.Links.Effects
