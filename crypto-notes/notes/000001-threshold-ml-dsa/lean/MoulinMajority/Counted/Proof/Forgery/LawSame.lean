import MoulinMajority.Counted.Proof.Forgery.Claims
import MoulinMajority.Counted.Proof.Forgery.LawWay
import MoulinMajority.Counted.Proof.Programs.LawSame
open Common Cost MoulinMajority.Counted.Programs MoulinMajority.ManyKeys
noncomputable section
namespace MoulinMajority.Counted.Forgery.Laws
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs
open Moulin.Engine (nth)
open Quantum (Same)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Counted.Programs.Flat (keeps_below comp_run step_comp top_same pieces_limit marked_limit askVal worth_ask sim_ora one_ora)
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} {k : Kit G} {M : ℕ}
attribute [local irreducible] Common.Sends

theorem plain_run (A : Adversary G α) : (plain α).run A = fun i => (A i).via Call.read := by
  funext i
  change aside _ (Prog.bind ((A i).serve (fun z (s : Unit) => (·, s) <$> z.read.via fun y => call (R := Two _ Nothing) (Sum.inl y)) ()) _) = _
  rw [serve_unit, ← _root_.Cost.via_via]
  refine (congrArg (aside _) ((bind_bind _ _ _).trans (Sim.bind_ret _))).trans ?_
  exact (congrArg (Prod.fst <$> ·) (keeps_below ..)).trans ((bind_bind _ _ _).trans (Sim.bind_ret _))
theorem digits_callVal (P : (z : Piece) → z.Ans) (w y : Bytes) (u : Stream) :
    digits (callVal (fun rid ω => oraVal P (.tie rid ω)) (.g w y) u) =
      joined ((rowAt w y).elim (partIn u .low) fun x => P (.tie x.1 x.2.1 x.2.2)) (partIn u .high) := by
  rw [digits_parts]
  simp only [callVal, rowAt]
  by_cases h : w = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = tieBytes x.1 x.2.1 x.2.2
  · rw [dif_pos h, dif_pos h]
    refine congrArg₂ joined (funext fun i => ?_) (funext fun i => by simp only [partIn]; rw [if_neg (by omega)])
    exact (if_pos i.isLt).trans (dif_pos i.isLt)
  · rw [dif_neg h, dif_neg h]; rfl
section
variable {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'} {pre ans}
theorem flat_same (H : ∀ z s, Programs.Twin ((Call.read z).serve L.host s) ((flat L pre ans).host z s)) (A : Adversary G α) {i}
    (e : pre i = i) : _root_.Quantum.Same (L.run ((plain α).run A) i) ((flat L pre ans).run A i) := by
  rw [plain_run]
  have := twin_same L Call.read _ H A i
  rwa [show L.first i = (flat L pre ans).first i from congrArg L.first e.symm] at this
theorem flat_twin (hh : ∀ y s, Programs.Twin ((Call.read (.h y)).serve L.host s) ((·, s) <$> ans s (.h y)))
    (H : ∀ s F z, Call.isOra z → (∀ y, z ≠ .h y) → ∃ r, Returns Never F ((Call.read z).serve L.host s) (r, s) ∧ Returns Never F (ans s z) r) :
    ∀ z s, Programs.Twin ((Call.read z).serve L.host s) ((flat L pre ans).host z s) := fun z s => by
  have o (e : Call.isOra z) (n : ∀ y, z ≠ .h y) : Programs.Twin ((Call.read z).serve L.host s) ((·, s) <$> ans s z) :=
    .inr fun F => let ⟨r, a, b⟩ := H s F z e n; ⟨(r, s), a, b.map _⟩
  cases z
  case h y => exact hh y s
  case a | hash | g | prf => exact o rfl nofun
  all_goals exact .inl (Sim.bind_ret _)
theorem joins {Z : Type} {V : Z → Type} {F : (z : Z) → V z} {p : Prog (Q' ⊕ Z) (Two R' V) Low} {q : Prog (Q' ⊕ Z) (Two R' V) High} {u v}
    (h : Returns Never F p u) (h' : Returns Never F q v) : Returns Never F (joined <$> p <*> q) (joined u v) :=
  (h.map joined).bind (h'.map _)
theorem answers_gives {s : L.σ} {F : (z : L.Z) → L.V z} {hash expand ora gen pub} (P : (z : Piece) → z.Ans) (U : (f : Fun) → f.Ans)
    (ha : ∀ rho, ∃ v, Programs.Yields L s Never F (.ora (.a rho)) v ∧ Returns Never F (expand rho) v)
    (hf : ∀ f, Programs.Yields L s Never F (.fn f) (callVal (fun rid ω => oraVal P (.tie rid ω)) f (U f)))
    (eo : ∀ z, Returns (R' := R') Never F (ora z) (P z)) (eg : ∀ w y p, p ≠ .hash → Returns Never F (gen w y p) (partIn (U (.g w y)) p))
    (eh : ∀ y, Returns Never F (pub (.hash y, .hash)) (U (.hash y)))
    (ep : ∀ key w y p, p ≠ .hash → Returns Never F (pub (.prf key w y, p)) (partIn (U (.prf key w y)) p)) (z : Call G) (e : z.isOra)
    (n : ∀ y, z ≠ .h y) :
    ∃ r, Returns Never F ((Call.read z).serve L.host s) (r, s) ∧ Returns Never F (answers hash expand ora gen pub z) r := by
  cases z
  case h y => exact absurd rfl (n y)
  case a rho => exact let ⟨v, a, b⟩ := ha rho; ⟨v, Returns.bind a .ret, b⟩
  case hash y => exact ⟨_, Returns.bind (hf (.hash y)) .ret, eh y⟩
  case prf key w y =>
    exact ⟨_, Returns.bind (hf (.prf key w y)) .ret,
      Returns.of_eq (digits_parts _).symm (joins (ep key w y .low nofun) (ep key w y .high nofun))⟩
  case g w y =>
    refine ⟨_, Returns.bind (hf (.g w y)) .ret, Returns.of_eq (digits_callVal P w y _).symm (joins ?_ (eg w y .high nofun))⟩
    cases rowAt w y
    exacts [eg w y .low nofun, eo _]
  all_goals simp [Call.isOra, Call.kind] at e
end

theorem kem_chain (ok : k.Ok) (last : α → State G → X Bool) {B : ByteAdversary G α} (h : Common.Sends ByteMove.isOra B M) (i) :
    _root_.Quantum.Same ((toMany k).run ((safe k false).run ((above k last).run B)) i) ((kemChain k M last).run B i) := by
  rw [show (above k last).run B = _ from (comp_run _ _ _).trans (comp_run _ _ _)]
  have a := step_comp (L₁ := coreL M last) (top_same false h) (pieces_limit (L := core last) pieces_ora (sends_low false ok h))
  have b := step_comp (L₁ := safeL k M) a
    (marked_limit (L := safe k false) (cut := funWay) pieces_fun (safe_light k) cut_fun (sends_sec last ok h))
  exact step_comp (L₁ := manyL k M) b (limit_same (sends_ring last ok h)) i
section
variable {last : α → State G → X Bool} {A : (x : SecretCall G) → x.Reply → Prop} {A' : (x : KemCall G) → x.Reply → Prop}
theorem core_ora {s F} (z) : Programs.Yields (coreL M last) s A F (.inl (.move (.online (.ora z)))) (oraVal F z) :=
  .limited rfl (.split (worth_ora F) (Returns.own .ret))
theorem core_ask {s F f u} (h : A (.ask f) u) : Programs.Yields (coreL M last) s A F (.inr (.ask f)) u :=
  .limited rfl (.split (worth_ora F) (Returns.down (x := SecretCall.ask f) h .ret))
theorem safe_ask {s F} (f) : Programs.Yields (safeL k M) s A' F (.ask f) (funVal F f) :=
  .limited rfl (.marked rfl (worth_fun F) (Returns.own .ret))
end
theorem kem_twin (last : α → State G → X Bool) :
    ∀ z s, Programs.Twin ((Call.read z).serve (kemChain k M last).host s) ((kemFlat k M last).host z s) := by
  have ora (s : (kemChain k M last).σ) (F) (z) :
      Programs.Yields (kemChain k M last) s Never F (.ora z) (oraVal (fun z => F (.inl (.inl (.inr z)))) z) :=
    .comp (.comp (.comp (.comp (top_ora (core_ora z)))))
  refine flat_twin (fun y s => .inr fun F => ⟨_, Returns.bind (ora s F (.h y)) .ret, .own .ret⟩) fun s F => answers_gives
    (fun z => F (.inl (.inl (.inr z)))) (funVal fun z => F (.inl (.inr z))) (fun rho => ⟨_, ora s F (.a rho), .own .ret⟩)
    (fun f => .comp (.comp (.comp (.comp (top_fn (fun _ _ => core_ora _) (core_ask (safe_ask f)))))))
    (fun _ => .own .ret) (fun w y p h => ?_) (fun _ => .own .ret) fun key w y p h => ?_
  all_goals exact Returns.of_eq (part_streamAt (fun z => F (.inl (.inr z))) _ p h).symm (.own .ret)
theorem kem_same (ok : k.Ok) (last : α → State G → X Bool) {A : Adversary G α} (h : Common.Sends Call.isOra A M) (i)
    (hi : ∀ h, (i h).length ≤ 4096) :
    _root_.Quantum.Same ((toMany k).run ((safe k false).run ((above k last).run ((plain α).run A))) i) ((kemFlat k M last).run A i) :=
  Flat.both (kem_chain ok last (sends h) i) (flat_same (kem_twin last) A (if_pos hi))

open MoulinMajority.Reduction
theorem up_chain (ok : k.Ok) (κ : ℕ) {B : ByteAdversary G Win} (h : Common.Sends ByteMove.isOra B M) :
    Common.Sends Ask.isOra ((keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) B)))) (2 ^ 22 * (M + 2)) ∧ ∀ i,
    _root_.Quantum.Same ((keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) B))) i) ((upChain k M κ).run B i) := by
  refine ⟨(Flat.up_chain ok κ h).1, ?_⟩
  rw [show reduced (k := k) B = _ from (comp_run _ _ _).trans (comp_run _ _ _)]
  have m := sends_move ok h
  have a := step_comp (L₁ := relayL k M) (top_same true h) fun i => Flat.both (fun σ g s => (relay_law k Win _ σ g s).symm)
    (marked_limit (L := relay' k Win) (cut := evenWay) pieces_even (relay_light k) cut_even (sends_relay ok h) i)
  have b := step_comp (L := simulator G) (L₁ := simL M G) a (by rw [← masked_same]; exact limit_same m)
  have c := step_comp (L₁ := oneL M G κ) b (limit_same (sends_box m))
  exact step_comp (L₁ := innerL M G) c (pieces_limit (L := keyFree G.caps) pieces_ora (sends_one _ κ (sends_box m)))
section
variable {A : (x : Move G) → x.Reply → Prop} {A'' : (x : Reduction.Ask) → x.Reply → Prop}
theorem relay_ora {s F z v} (h : A (.online (.ora z)) v) : Programs.Yields (relayL k M) s A F (.inl (.move (.online (.ora z)))) v :=
  .limited rfl (.marked rfl (worth_even F) (Returns.down (x := Move.online (.ora z)) h .ret))
theorem relay_ask {s F} (f) : Programs.Yields (relayL k M) s A F (.inr (.ask f)) (askVal s.2 (evenVal F) f) :=
  .limited rfl (.marked rfl (worth_even F) (Returns.side (worth_map (worth_ask s.2 _ f) _)))
theorem inner_tie {s F} (rid ω) : Programs.Yields (innerL M G) s A'' F (.ora (.tie rid ω)) (oraVal F (.tie rid ω)) :=
  .limited rfl (.split (worth_ora F) (Returns.own .ret))
theorem inner_a {s F} (rho) : Programs.Yields (innerL M G) s A'' F (.ora (.a rho)) (if rho = rhoOf s.2.2.1 then s.2.1 else F (.a rho)) := by
  refine .limited rfl (.split (worth_ora F) ?_)
  change Returns _ _ (if rho = rhoOf s.2.2.1 then _ else _) _
  exact Returns.ite (·, s.2) .ret (.own .ret)
end
theorem shelved_gives {Z : Type} {V : Z → Type} {F : (z : Z) → V z} (t : Programs.Shelf G) (P : (z : (Fun ⊕ Place) × Part) → Parts (Fun ⊕ Place) z)
    {cell : (z : (Fun ⊕ Place) × Part) → Prog (Q' ⊕ Z) (Two R' V) z.2.Ans} (h : ∀ z, Returns Never F (cell z) (P z)) (w y : Bytes)
    (p : Part) (e : p ≠ .hash) : Returns Never F (shelved t cell w y p) (partIn (askVal t (evenVal P) (.g w y)) p) := by
  simp only [shelved, heldOf, cellOf, askVal]
  cases t.nameOf w y with
  | none => exact Returns.of_eq (part_streamAt P _ p e).symm (h _)
  | some c =>
    simp only [Option.elim_some, Option.bind_some]
    cases t.held (c, w, y.drop 67)
    exacts [Returns.of_eq (part_streamAt P _ p e).symm (h _), .ret]
variable {L' : Layer Mat Reduction.Ask.Reply Chain.Claim I' R' α'} {κ : ℕ}
theorem up_h (y : Bytes) (s : (upChain k M κ).σ) :
    (upChain k M κ).host (.ora (.h y)) s = .ask (.inl (.hashCall y)) fun o => .ret (o, s) := rfl
theorem up_twin {hash : Bytes → Prog (Q' ⊕ UpZ ⊕ L'.Z) (Two R' (Two UpV L'.V)) Out} {set : L'.σ → Chain.Cover}
    (hh : ∀ y s, right (L'.host (.hashCall y) s) = (·, s) <$> (set s y).elim (hash y) pure) :
    ∀ z s, Programs.Twin ((Call.read z).serve ((upChain k M κ).comp L').host s) ((flat ((upChain k M κ).comp L') id fun s =>
      upAns hash s.1.1.1.1.2.2 (rhoOf s.1.2.2.2.1) s.1.2.2.1 (set s.2)).host z s) := by
  refine flat_twin (fun y s => .inl ?_) fun s F => answers_gives (fun z => F (.inl (.inr z)))
    (askVal s.1.1.1.1.2.2 (evenVal fun z => F (.inl (.inl (.inl (.inl (.inr z)))))))
    (fun rho => ⟨_, .comp (.comp (.comp (.comp (.comp (.comp (top_ora (relay_ora (sim_ora (one_ora (inner_a rho)))))))))), ?_⟩)
    (fun f => .comp (.comp (.comp (.comp (.comp (.comp (top_fn (fun _ _ => relay_ora (sim_ora (one_ora (inner_tie _ _)))) (relay_ask f))))))))
    (fun _ => .own .ret) (shelved_gives _ _ fun _ => .own .ret) (fun _ => .own .ret)
    fun key w y p h => Returns.of_eq (part_streamAt (fun z => F (.inl (.inl (.inl (.inl (.inr z)))))) _ p h).symm (.own .ret)
  · refine (Sim.bind_ret _).trans ?_
    change _ <$> ((upChain k M κ).host (.ora (.h y)) s.1).serve _ s.2 = _
    rw [up_h]
    change _ <$> Prog.bind (right (L'.host (.hashCall y) s.2)) _ = _
    erw [hh]
    exact (bind_bind _ _ _).trans (bind_bind _ _ _)
  · exact Returns.ite id .ret (.own .ret)
theorem key_same (ok : k.Ok) (κ : ℕ) {A : Adversary G Win} (h : Common.Sends Call.isOra A M) (i) :
    _root_.Quantum.Same ((toMLWE G.caps).run (inner k κ A) i) ((keyFlat k M κ).run A i) :=
  have u := up_chain ok κ (sends h)
  have v := step_comp (L₁ := keyL M G) u.2 (limit_same u.1) i
  Flat.both v (flat_same (up_twin (L' := keyL M G) (set := fun s => s.2.set) fun y s => by
    change right (_ <$> Hop.lower (_ <$> (s.2.set y).elim _ _)) = _
    cases s.2.set y <;> rfl) A rfl)
theorem sis_same (ok : k.Ok) (κ : ℕ) {A : Adversary G Win} (h : Common.Sends Call.isOra A M) (i) :
    _root_.Quantum.Same ((toSelfTarget G.caps).run (inner k κ A) i) ((sisFlat k M κ).run A i) :=
  have u := up_chain ok κ (sends h)
  have v := step_comp (L₁ := sisL M G) u.2 (limit_same u.1) i
  Flat.both v (flat_same (up_twin (L' := sisL M G) (set := fun s => s.2.set) fun y s => by
    change right (_ <$> Chain.upper (_ <$> (s.2.set y).elim _ _)) = _
    cases s.2.set y <;> rfl) A rfl)
end MoulinMajority.Counted.Forgery.Laws
