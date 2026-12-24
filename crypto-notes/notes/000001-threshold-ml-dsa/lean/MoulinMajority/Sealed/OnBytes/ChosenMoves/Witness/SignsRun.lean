import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsDesk
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsTable
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsFormsPhase
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsMove
/-! # The network makes a key, moves it, and makes the new committee sign -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)
open MoulinMajority.Witness.More (fineTable)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {U : Sequel}

/-- The state after the move. -/
structure Handed' (key key' : KeyInfo) (v v' : Sit → Vals) (c : Board) : Prop where
  (clear : Clear c) (trusted : Trusted (seen c)) (line : ∀ j r, (ages (seen c) j r).Nodup) (old : Named (seen c).events key) (moved : Named (seen c).events key')
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → x = .inr (.copy 0 0) ∧ ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tH key ∧ z.2.1 = one
  ran : Ran (seen c) (tH key) one
  held : ∀ j ∈ Tri.members 0, ∃ κ, (zeros 64, key, v j, κ) ∈ (c.state j).1.1.2.named
  desk : ∀ j ∈ new, (c.state j).1.1.2.armed = [] ∧ (c.state j).1.1.2.procs 2 = none ∧ ∃ κ, (c.state j).1.1.2.named = [(zeros 64, key', v' j, κ)]
/-- The state after the moves l. -/
def told (o : Answers) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (c : Board) : Board := (eval o ((telling kem l).serve rule.answer c)).2
theorem told_cons (o x l) (c : Board) : told o (x :: l) c = told o l (eval o (rule.answer (.step x.1 0 x.2) c)).2 :=
  congrArg Prod.snd (eval_bind o (rule.answer (.step x.1 0 x.2) c) fun r => (telling kem l).serve rule.answer r.2)
theorem told_append (o l l') (c : Board) : told o (l ++ l') c = told o l' (told o l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => rw [List.cons_append, told_cons, ih, told_cons]
theorem told_bids (o) (l : List (Sit × Bid)) (c : Board) : told o (l.map fun x => (x.1, .inr x.2)) c = after o l c := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => rw [List.map_cons, told_cons, ih, after_cons]
abbrev ruleV : Model (onBytes kem Tri) := vetting kem Tri
def toldV (o : Answers) (l : List (Sit × (Command (types Tri Unit) ⊕ Bid))) (c : Board) : Board := (eval o ((telling kem l).serve ruleV.answer c)).2
theorem toldV_cons (o x l) (c : Board) : toldV o (x :: l) c = toldV o l (eval o (ruleV.answer (.step x.1 0 x.2) c)).2 :=
  congrArg Prod.snd (eval_bind o (ruleV.answer (.step x.1 0 x.2) c) fun r => (telling kem l).serve ruleV.answer r.2)
theorem toldV_append (o l l') (c : Board) : toldV o (l ++ l') c = toldV o l' (toldV o l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih => rw [List.cons_append, toldV_cons, ih, toldV_cons]
theorem same_of (o l) (c : Board) (h : ∀ x ∈ l, Vetted c.log x.2) : toldV o l c = told o l c := by
  induction l generalizing c with
  | nil => rfl
  | cons y l ih =>
    rw [toldV_cons, told_cons, Vetted.passes_on c _ _ _ (h y (.head _))]
    refine ih _ fun x m z u => ?_
    obtain ⟨j, r, x', y', n, w, k⟩ := h x (.tail _ m) z u
    exact ⟨j, r, x', y', n, Vetted.grows' c _ _ _ o _ (eval_mem _ _) w, k⟩
theorem memV (o : Answers) (p : Prog (Threshold.Move (onBytes kem Tri)) Threshold.Move.Reply Unit) :
    eval o (p.serve ruleV.answer start) ∈ (fixed o (ruleV.play Tri.corrupt fun _ => p)).support := by
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(([], ()), start.state, start.shared), ?_, by rw [show Tri.corrupt = ∅ from rfl, toList_empty]; exact eval_mem _ _⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem handedV {S S' : Sc} (ok : Plot S 0) (ok' : Plot S' fun j => if j ∈ Tri.members 0 then S.v j else 0) (t₁ : S.t = tK) (t₂ : S'.t = tH S.key) (home : S.key.committee = 0)
    (g₂ : S'.g = S.g) (T₂ : S'.T = 0) (k₂ : S'.key = { S.key with runNo := 1, committee := 1 }) (s₁ : S.sto = 4) (s₂ : S'.sto = 3) :
    ∃ l, ∀ o a, Steps o a → (∀ j, Quiet S.g S.T j (a j)) → toldV o (l.map fun x => (x.1, .inr x.2)) start = after o l start ∧ GatedAt 1 (seen (after o l start)) ∧ Handed' S.key S'.key S.v S'.v (after o l start) ∧
      (∀ j ∈ new, ∃ N, Desked S' (fun j => if j ∈ Tri.members 0 then S.v j else 0) 1 N 7 j ((after o l start).state j).1.1.2) ∧ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ (∀ x ∈ l₁, joining (G := Tri) (.inr x.2) = none) ∧
        ((zeros 64, S.key, roster 0) ∈ ((after o l₁ start).state ⟨0, by decide⟩).2.2 ∧ ∀ x ∈ l₂, ∀ p task period seed key old new, x.2 = .open p task period seed (some key) old new → old = roster 0) ∧
        ∀ x ∈ l₂, Vetted (K := kem) (after o l₁ start).log (.inr x.2) ∧ ∀ z ∈ joining (G := Tri) (.inr x.2), z = (zeros 64, S.key) := by
  obtain ⟨l₁, hl₁, h₁⟩ := wholeG ok (formPart _ ok.kind) 0 (fun _ => .open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) fun _ _ _ u => by rw [home] at u; cases u
  obtain ⟨l₂, hl₂, h₂⟩ := wholeG ok' (formPart _ ok'.kind) 1 (fun j => .open 1 (encode (partsOf (tH S.key))) 0 0 (if j ∈ Tri.members 0 then none else some S.key) (roster 0) (roster 1)) fun j _ u _ => by
    have fit := kind_ok ok'.kind
    rw [sits, t₂, show seats (tH S.key) = univ from all_seats _] ; rw [t₂, s₂] at u; rw [t₂] at fit; rw [k₂, s₂]
    have hj : j ∈ Tri.members 1 := by
      by_contra x
      have x : j ∈ Tri.members 0 := (by decide : ∀ j : Sit, j ∉ Tri.members 1 → j ∈ Tri.members 0) j x
      have : takesOf (tH S.key) j = 5 := if_pos x
      have : MoulinMajority.Linking.passAt (tH S.key) = 3 := rfl
      omega
    refine ⟨nofun, hj, rfl, code_one.symm, rfl, fit, by rintro _ ⟨⟩; rfl, le_rfl, fun i _ => ⟨by simp, ?_⟩⟩
    show 5 ≤ if i ∈ Tri.members 0 then 5 else 6
    split_ifs <;> omega
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  have a₁ : sits S.t = Tri.members 0 := by rw [sits, inter_univ]; exact t₁ ▸ MoulinMajority.ByteMove.Hand.Script.Kind.act rfl
  have a₂ : sits S'.t = univ := by rw [sits, show seats S'.t = univ from t₂ ▸ all_seats _, univ_inter]
  have ne : one ≠ 0 := fun e => by have := congrFun e 0; revert this; decide
  have other (j : Sit) : j ∉ Tri.members 0 ↔ j ∈ Tri.members 1 := by revert j; decide
  refine ⟨l₁ ++ l₂, fun o a st q => ?_⟩
  let M (t : Task Tri) (r : Dig) := t = tK ∧ r = 0 ∨ t = tH S.key ∧ r = one
  obtain ⟨z₁, g₁⟩ := h₁ _ a S.T start M st q (fun j u i h out => by rw [t₁]; exact (q j).make (a₁ ▸ u) ..) (.inl (by rw [t₁]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₁]; nofun, fun j u d _ => by
      rw [t₁]
      refine ⟨_, ⟨fun _ => none, ∅⟩, .make (a₁ ▸ u), ?_, rfl⟩
      rw [Desk.holds, (formPart tK (.inl rfl)).shape]; exact if_pos rfl⟩
    ⟨⟨fun _ h => (nomatch h), fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ => rfl⟩, fun j u => by
      rw [levelN_none, if_pos u, Nat.zero_min]; exact ⟨rfl, fun _ _ => rfl, nofun, ⟨fun _ => none, ∅⟩, rfl⟩, fun _ _ => rfl, fun _ => id,
      fun l _ _ _ _ _ _ e => (by cases l <;> cases e), fun _ _ _ _ _ h => (nomatch h), fun _ => ⟨fun _ => List.nodup_nil, fun _ h => (nomatch h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [levelN_none] at h; split_ifs at h <;> omega)⟩
  generalize hc : after o l₁ start = c at z₁ g₁
  have lv (j) (u : j ∈ Tri.members 0) : levelN S 28 ∅ j = 28 := by rw [levelN_none, a₁, if_pos u, t₁]; rfl
  have held (j) (u : j ∈ Tri.members 0) : ∃ κ, (c.state j).1.1.2.named = [(zeros 64, S.key, S.v j, κ)] := by
    obtain ⟨κ, w⟩ := (z₁.desk j (a₁ ▸ u)).named
    rw [lv j u, if_pos (by rw [t₁, s₁]; decide)] at w
    exact ⟨κ, w⟩
  have key₁ : Named (seen c).events S.key := z₁.stored ⟨j₀, by rw [lv _ (by decide), t₁, s₁]; decide⟩
  obtain ⟨z₂, g₂'⟩ := h₂ _ a S.T c M st (g₂ ▸ q) (fun j _ i h out => by rw [t₂, T₂]; exact ((q j).move ..).trans (by split_ifs <;> rfl)) (.inr (by rw [t₂]; exact ⟨rfl, rfl⟩))
    ⟨by rw [t₂]; rintro _ ⟨⟩; exact key₁, fun j _ d e => by
      rw [t₂, Desk.holds, (formPart _ (t₂ ▸ ok'.kind)).shape]
      by_cases u : j ∈ Tri.members 0
      · obtain ⟨κ, w⟩ := held j u
        have w : d.named.lookup (zeros 64) = some (S.key, S.v j, κ) := by rw [e, w]; exact List.lookup_cons_self
        beta_reduce
        rw [if_pos u, if_pos u]
        refine ⟨_, ⟨κ, Tri.members 1⟩, .hand _ _ u home w, (if_pos rfl).trans ((if_pos u).trans ?_), rfl⟩
        show (d.named.lookup (zeros 64)).bind _ = _
        rw [w]; exact if_pos rfl
      · beta_reduce
        rw [if_neg u, if_neg u]
        exact ⟨_, ⟨fun _ => none, Tri.members 1⟩, .join _ ((other j).1 u) home, (if_pos rfl).trans (if_neg u), rfl⟩⟩
    ⟨z₁.clear, fun j u => by
      rw [levelN_none, if_pos u, Nat.zero_min]
      refine ⟨?_, fun r w => ?_, nofun, ⟨fun _ => none, ∅⟩, (List.append_nil _).symm⟩ <;> by_cases x : j ∈ sits S.t
      exacts [(z₁.desk j x).armed, by rw [z₁.rest j x]; rfl, (z₁.desk j x).free r (.inl (by omega)), by rw [z₁.rest j x]; rfl], fun _ _ => rfl, fun _ => id, z₁.trusted, z₁.marks,
      fun j => ⟨(z₁.line j).1, fun k h => (by rw [t₂, (z₁.line j).2.2 _ (by rw [t₁]; exact ne)] at h; cases h), fun _ _ => rfl⟩,
      fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun ⟨j, h⟩ => (by rw [levelN_none] at h; split_ifs at h <;> omega), fun j k h => (by rw [levelN_none] at h; split_ifs at h <;> omega)⟩
  have v₁ : ∀ x ∈ l₁.map (fun x => (x.1, (.inr x.2 : Command (types Tri Unit) ⊕ Bid))), Vetted (K := kem) start.log x.2 := fun x m z u => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rcases hl₁ b mb with ⟨y, e⟩ | e <;> (dsimp only at u; rw [e] at u; cases u)
  have v₂ : ∀ x ∈ l₂.map (fun x => (x.1, (.inr x.2 : Command (types Tri Unit) ⊕ Bid))), Vetted (K := kem) c.log x.2 := fun x m z u => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    rcases hl₂ b mb with ⟨y, e⟩ | e
    · dsimp only at u; rw [e] at u; cases u
    dsimp only at u e; rw [e] at u
    split_ifs at u
    · cases u
    have pf := (parts_fit (t₂ ▸ ok'.kind : MoulinMajority.ByteMove.Hand.Kind (tH S.key))).1
    have ez : z = (zeros 64, S.key) := by
      have : some (((decodeParts (encode (partsOf (tH S.key)))).getD []).getD 5 [], S.key) = some z := u
      rw [pf] at this; exact (Option.some.inj this).symm
    subst ez
    obtain ⟨i, r, x, y, n, w, k₁, k₂⟩ := key₁
    obtain ⟨e₁, w₁, q₁⟩ := List.mem_map.1 w
    obtain ⟨e₂, w₂, rfl⟩ := List.mem_map.1 w₁
    cases e₂ with
    | step => cases q₁; exact ⟨_, _, _, _, _, w₂, k₁, k₂⟩
    | corrupt => cases q₁
  refine ⟨by rw [List.map_append, toldV_append, same_of _ _ _ v₁, told_bids, hc, same_of _ _ _ v₂, told_bids, after_append, hc], ?_⟩
  rw [after_append, hc]
  generalize after o l₂ c = c' at z₂ g₂' ⊢
  have lv' (j) (u : j ∈ Tri.members 1) : levelN S' 28 ∅ j = 7 := by rw [levelN_none, a₂, if_pos (mem_univ _), t₂, show takesOf (tH S.key) j = 6 from if_neg ((other j).2 u)]; rfl
  refine ⟨g₂' (g₁ fun l _ _ _ _ _ _ e => by cases l <;> cases e), ?_, fun j u => ⟨_, lv' j u ▸ z₂.desk j (a₂ ▸ mem_univ j)⟩,
    l₁, l₂, rfl, fun x m => by rcases hl₁ x m with ⟨_, e⟩ | e <;> rw [e] <;> rfl, ⟨by
      obtain ⟨κ, w⟩ := held j₀ (by decide)
      rw [hc, z₁.clear.kept, keptOf, w]; exact .head _, fun x m _ _ _ _ _ _ _ u => by
      rcases hl₂ x m with ⟨_, e⟩ | e <;> rw [e] at u
      · cases u
      · exact (Bid.open.inj u).2.2.2.2.2.1.symm⟩, fun x m => ⟨hc ▸ v₂ _ (List.mem_map_of_mem m), fun z u => ?_⟩⟩
  swap
  · rcases hl₂ x m with ⟨y, e⟩ | e <;> rw [e] at u
    · cases u
    split_ifs at u
    · cases u
    have : some (((decodeParts (encode (partsOf (tH S.key)))).getD []).getD 5 [], S.key) = some z := u
    rw [(parts_fit (t₂ ▸ ok'.kind : MoulinMajority.ByteMove.Hand.Kind (tH S.key))).1] at this; exact (Option.some.inj this).symm
  refine ⟨z₂.clear, z₂.trusted, fun j => (z₂.line j).1, let ⟨i, r, x, y, n, u, v⟩ := key₁; ⟨i, r, x, y, n, z₂.kept u, v⟩,
    z₂.stored ⟨j₁, by rw [lv' _ (by decide), t₂, s₂]; show 3 + 3 < 7; decide⟩, z₂.marks,
    by have := z₂.ran ⟨j₁, by rw [lv' _ (by decide)]; decide⟩; rwa [t₂] at this, fun i u => ?_, fun i u => ?_⟩
  · obtain ⟨κ, w⟩ := held i u
    obtain ⟨_, w'⟩ := (z₂.desk i (a₂ ▸ mem_univ i)).named
    exact ⟨κ, by rw [w', w]; exact .head _⟩
  · have dk := z₂.desk i (a₂ ▸ mem_univ i)
    obtain ⟨κ, w⟩ := dk.named
    rw [lv' i u, if_pos (by rw [t₂, s₂]; show 3 + 3 < 7; decide), z₁.rest i (by rw [a₁]; exact (other i).2 u)] at w
    exact ⟨dk.armed, dk.free 2 (.inl (by omega)), κ, w⟩
theorem told_suffix (o l) (c : Board) : (seen c).events <:+ (seen (told o l c)).events := by
  induction l generalizing c with
  | nil => exact List.suffix_rfl
  | cons x l ih =>
    rw [told_cons]
    refine List.IsSuffix.trans (List.IsSuffix.map _ (List.IsSuffix.map _ ?_)) (ih _)
    refine leaves_at (P := fun r : _ × Board => c.log.events <:+ r.2.log.events) ?_ _ (eval_mem o _)
    rw [Model.answer]
    split_ifs
    swap; · exact List.suffix_rfl
    exact Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun u _ => Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun ⟨⟨y, s⟩, sh⟩ _ => List.suffix_cons ..
theorem seen_step (c : Board) (i x y st sh) : seen ⟨c.log.add (.step i 0 x y []), st, sh⟩ = (seen c).add (.step i 0 (x.map id fun _ => .copy 0 0) y []) := rfl
theorem two_ne : two ≠ 0 ∧ two ≠ one := ⟨fun h => absurd (congrFun h 0) (by decide), fun h => absurd (congrFun h 0) (by decide)⟩
def lev (n : ℕ) (D : Finset Sit) (j : Sit) : ℕ := if j ∈ new then lvl n D j else 0
variable (U) in
/-- Each member of the new committee stands at its level, from the state c₀ on. -/
structure Runs (key : KeyInfo) (c₀ : Board) (n : ℕ) (D : Finset Sit) (c : Board) : Prop where
  (clear : Clear c) (desk : ∀ j ∈ new, Placed U (lev n D j) j (c.state j).1.1.2) (rest : ∀ j ∉ new, (c.state j).1.1.2 = (c₀.state j).1.1.2)
  (kept : (seen c₀).events ⊆ (seen c).events) (trusted : Trusted (seen c))
  marks : ∀ i run x y l, .step i run x y l ∈ (seen c).events → (x = .inr (.copy 0 0) ∨ x = .inl (.sign (asked U.key)) ∧ 20 < lev n D i) ∧
    ∀ z ∈ y.mark, z.1 = tK ∧ z.2.1 = 0 ∨ z.1 = tH key ∧ z.2.1 = one ∨ z.1 = tB U.key ∧ z.2.1 = two
  line : ∀ j, (∀ r, (ages (seen c) j r).Nodup) ∧ ∀ k ∈ ages (seen c) j two, k < ageAt (lev n D j)
  approved : ∀ j, 20 < lev n D j → (seen c).Started j 0 (.sign (asked U.key))
  second : ∀ j, 22 < lev n D j → ∃ z, Spoke (seen c) j (tB U.key) two 20 (MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z)
  sixth : ∀ j, 26 < lev n D j → Spoke (seen c) j (tB U.key) two 24 (MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator)
variable {key : KeyInfo} {c₀ : Board}
theorem lev_other {n D} {i j : Sit} (u : i ≠ j) : lev n (insert j D) i = lev n D i := by rw [lev, lev, lvl_other u]
theorem Runs.step {n D c j} (h : Runs U key c₀ n D c) (hD : j ∉ D) (hj : j ∈ new) {y : Said Tri} {d u w}
    (cl : Clear ⟨c.log.add (.step j 0 (moveAt U n j) y []), update c.state j ((((0, 0), d), u), w), c.shared⟩)
    (d₁ : Placed U (n + 1) j d) (d₂ : y.mark = markAt U n) (d₃ : y.trusts = none)
    (d₄ : n = 22 → ∃ z, y.word = .octets (MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z))
    (d₅ : n = 26 → y.word = .octets (MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator)) :
    Runs U key c₀ n (insert j D) ⟨c.log.add (.step j 0 (moveAt U n j) y []), update c.state j ((((0, 0), d), u), w), c.shared⟩ := by
  have old : lev n D j = n := by rw [lev, if_pos hj, lvl_out hD]
  have now : lev n (insert j D) j = n + 1 := by rw [lev, if_pos hj, lvl_self]
  have both (k : ℕ) (i) (v : k < lev n (insert j D) i) : k < lev n D i ∨ i = j ∧ n = k := by
    by_cases w : i = j
    · subst w; rw [now] at v; rw [old]
      exact (Nat.lt_succ_iff_lt_or_eq.1 v).imp_right fun e => ⟨rfl, e.symm⟩
    · exact .inl (lev_other w ▸ v)
  have up (i) : lev n D i ≤ lev n (insert j D) i := by
    by_cases w : i = j
    · subst w; omega
    · rw [lev_other w]
  have ag (i r) := ages_add (seen c) j ((moveAt U n j).map id fun _ => .copy 0 0) y i r (t := tB U.key) (rid := two) (k := if n = 0 ∨ n = 20 then none else some (ageAt n))
    (by rw [d₂, markAt]; split_ifs <;> rfl)
  refine ⟨cl, fun i hi => ?_, fun i hi => ?_, fun _ m => .tail _ (h.kept m), trusted_add h.trusted _ _ fun z m => (by rw [d₃] at m; cases m), fun i run x z l v => ?_, fun i => ?_,
    fun i v => (both 20 i v).elim (fun v => ?_) fun w => ?_, fun i v => (both 22 i v).elim (fun v => ?_) fun w => ?_, fun i v => (both 26 i v).elim (fun v => ?_) fun w => ?_⟩
  · by_cases v : i = j
    · subst v; dsimp only; rw [now, update_self]; exact d₁
    · dsimp only; rw [lev_other v, update_of_ne v]; exact h.desk i hi
  · dsimp only; rw [update_of_ne fun e : i = j => hi (e ▸ hj)]; exact h.rest i hi
  · rcases List.mem_cons.1 v with v | v
    · cases v
      refine ⟨?_, fun z w => ?_⟩
      · rw [now]; unfold moveAt; split_ifs
        exacts [.inl rfl, .inr ⟨rfl, by omega⟩, .inl rfl]
      · rw [d₂, markAt] at w; split_ifs at w <;> cases w
        exact .inr (.inr ⟨rfl, rfl⟩)
    · exact ⟨(h.marks _ _ _ _ _ v).1.imp_right fun w => ⟨w.1, w.2.trans_le (up i)⟩, (h.marks _ _ _ _ _ v).2⟩
  · rw [seen_step]
    obtain ⟨l₁, l₂⟩ := h.line i
    have mono : ageAt n ≤ ageAt (n + 1) := by unfold ageAt; split_ifs <;> omega
    refine ⟨fun r => ?_, ?_⟩
    · rw [ag]; split_ifs with v w
      · exact l₁ r
      · obtain ⟨rfl, rfl⟩ := v
        exact List.nodup_cons.2 ⟨fun x => by have := l₂ _ x; rw [old] at this; omega, l₁ _⟩
      · exact l₁ r
    · rw [ag]
      by_cases v : j = i
      · subst v
        rw [if_pos ⟨rfl, rfl⟩, now]; rw [old] at l₂
        split_ifs with w
        · exact fun k x => (l₂ k x).trans_le mono
        · have : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
          exact fun k x => (List.mem_cons.1 x).elim (fun _ => by omega) fun x => by have := l₂ k x; omega
      · rw [if_neg fun e => v e.1, lev_other (Ne.symm v)]; exact l₂
  · obtain ⟨o, l, t⟩ := h.approved i v; exact ⟨o, l, .tail _ t⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨y, [], .head _⟩
  · obtain ⟨z, run, x, y, l, t, t'⟩ := h.second i v; exact ⟨z, run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    obtain ⟨z, e⟩ := d₄ rfl
    exact ⟨z, 0, _, y, [], .head _, d₂, e⟩
  · obtain ⟨run, x, y, l, t, t'⟩ := h.sixth i v; exact ⟨run, x, y, l, .tail _ t, t'⟩
  · obtain ⟨rfl, rfl⟩ := w
    exact ⟨0, _, y, [], .head _, d₂, d₅ rfl⟩
theorem Runs.same {n D n' D' c} (h : Runs U key c₀ n D c) (e : ∀ j, lev n' D' j = lev n D j) : Runs U key c₀ n' D' c :=
  ⟨h.clear, fun j u => e j ▸ h.desk j u, h.rest, h.kept, h.trusted, fun i run x y l v => e i ▸ h.marks i run x y l v, fun j => e j ▸ h.line j, fun j => e j ▸ h.approved j,
    fun j => e j ▸ h.second j, fun j => e j ▸ h.sixth j⟩
theorem Handed'.runs {v c} (h : Handed' key U.key v U.v c) : Runs U key c 0 ∅ c := by
  have lv (j) : lev 0 ∅ j = 0 := by rw [lev, lvl_out (notMem_empty j), ite_self]
  refine ⟨h.clear, fun j u => ?_, fun _ _ => rfl, fun _ => id, h.trusted, fun i run x y l v => ⟨.inl (h.marks _ _ _ _ _ v).1, fun z m => ((h.marks _ _ _ _ _ v).2 z m).imp_right .inl⟩,
    fun j => ⟨h.line j, fun k m => ?_⟩, fun j u => by rw [lv] at u; omega, fun j u => by rw [lv] at u; omega, fun j u => by rw [lv] at u; omega⟩
  · rw [lv]; exact ⟨(h.desk j u).1, fun _ => (h.desk j u).2.1, (h.desk j u).2.2, nofun⟩
  · obtain ⟨e, m, w⟩ := List.mem_filterMap.1 m
    rcases e with ⟨i, run, x, ⟨_, _, _ | ⟨t, r, n⟩, _, _, _⟩, l⟩ | _
    · cases w
    · dsimp only at w; split_ifs at w with u
      obtain ⟨-, rfl⟩ := u
      exact ((h.marks _ _ _ _ _ m).2 _ rfl).elim (fun e => (two_ne.1 e.2).elim) fun e => (two_ne.2 e.2).elim
    · cases w
theorem Runs.tells {n D c j} (h : Runs U key c₀ n D c) (hD : j ∉ D) (hj : j ∈ new) (home : U.key.committee = 1) : Tells c j (moveAt U n j) (givenAt U n j) := by
  have old : lev n D j = n := by rw [lev, if_pos hj, lvl_out hD]
  unfold moveAt givenAt
  split_ifs with c₁ c₂
  · obtain ⟨r, e⟩ := (h.desk j hj).named
    exact .batch _ (U.v j, r) hj home (by rw [e]; exact List.lookup_cons_self)
  · refine .approve _ fun t ⟨o, l, m⟩ => ?_
    have := (h.marks j 0 (.inl t) o l (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩)).1
    rw [old] at this
    exact this.elim nofun fun v => by omega
  · unfold feedB; split_ifs
    exacts [.old _ _ (.feed ..), .sign, .online _]
theorem fixed_through {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (g : (z : Z) → V z) (g' : (z : Z') → V' z)
    (h : ∀ z, fixed g' (r z) = .pure (g z)) (p : Prog Z V α) : fixed g' (p.via r) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (Hop.fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem last_of {α} (P : α → Prop) (L : List α) (h : ∃ a ∈ L, P a) : ∃ b e b', L = b ++ e :: b' ∧ P e ∧ ∀ a ∈ b', ¬ P a := by
  induction L with
  | nil => obtain ⟨_, m, _⟩ := h; cases m
  | cons a L ih =>
    by_cases u : ∃ a ∈ L, P a
    · obtain ⟨b, e, b', rfl, p⟩ := ih u; exact ⟨a :: b, e, b', rfl, p⟩
    · obtain ⟨x, m, p⟩ := h
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨[], x, L, rfl, p, fun y my py => u ⟨y, my, py⟩⟩
      · exact absurd ⟨x, m, p⟩ u
theorem Handed'.handover {key v v' c} (home : key.committee = 0) (h : Handed' key { key with runNo := 1, committee := 1 } v v' c) (hr : GatedAt 1 (seen c)) : Handover (seen c) key 1 one := by
  obtain ⟨i₀, r₀, x₀, y₀, n₀, u₀, v₀, -⟩ := h.moved
  obtain ⟨b, ev, b', e, ⟨i, r, x, y, n, rfl, v⟩, fst⟩ := last_of (fun ev : Event (layered W) => ∃ i r x y n, ev = .step i r x y n ∧ y.stored = some { key with runNo := 1, committee := 1 }) _ ⟨_, u₀, _, _, _, _, _, rfl, v₀⟩
  have u : Event.step i r x y n ∈ (seen c).events := by rw [e]; exact List.mem_append_right _ (.head _)
  obtain ⟨t, rid, k, mk, -, mi, mm, -, -, -, -, all⟩ := hr b i r x y n b' e _ v rfl
  obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := (h.marks _ _ _ _ _ u).2 _ mk
  · exact absurd (show Tri.members 1 = _ from mm) (by decide)
  refine ⟨b, i, r, x, y, n, b', k, e, v.trans (by rw [code_one]), by rw [home]; exact mk, mi, fun ⟨j, r', x', y', n', m', s'⟩ => fst _ m' ⟨j, r', x', y', n', rfl, s'.trans (by rw [code_one])⟩, fun j _ q hq => ?_⟩
  rw [home]; exact all j (mem_sdiff.2 ⟨(by decide : ∀ j : Sit, j ∈ Tri.members 0 ∪ Tri.members 1) j, notMem_empty _⟩) q hq
theorem signs_of (keyPart : KeyPart) (batchPart : BatchPart) (phasePart : PhasePart) : Signs := by
  obtain ⟨S, S', ok, ok', t₁, t₂, home, g₂, T₂, k₂, s₁, s₂, fine, t0, α, α', α0, α0', li, li'⟩ := keyPart formPart
  obtain ⟨U₀, e₁, e₂, b₀, f₀⟩ := batchPart S'.key S'.v α' (by rw [k₂]) li'
  obtain ⟨BW, qW, σ, ph⟩ := phasePart U₀ α' b₀ f₀ (by rw [e₁, k₂]; exact t0) α0' (e₂ ▸ li')
  let U : Sequel := { U₀ with BW := BW, qW := qW, σ := σ }
  have bt : U.Batch := ⟨b₀.home, b₀.plain, b₀.first, b₀.done, b₀.early, b₀.enter, b₀.late, b₀.ready, b₀.echo⟩
  have uk : U.key = { S.key with runNo := 1, committee := 1 } := e₁.trans k₂
  obtain ⟨l₀, h₀⟩ := handedV ok ok' t₁ t₂ home g₂ T₂ k₂ s₁ s₂
  obtain ⟨f, s, -, tb⟩ := tableNext S.T U.T U.key (t₁ ▸ ok.ok.plain) bt.plain
  have first (m) : Handed' S.key U.key S.v U.v (after (tableWith fineTable f s m) l₀ start) := by
    obtain ⟨a, q, -, st⟩ := tb m
    have := (h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1).2.2.1
    rwa [← e₁, ← e₂] at this
  have firstV (m) : toldV (tableWith fineTable f s m) (l₀.map fun x => (x.1, .inr x.2)) start = after (tableWith fineTable f s m) l₀ start ∧ GatedAt 1 (seen (after (tableWith fineTable f s m) l₀ start)) := by
    obtain ⟨a, q, -, st⟩ := tb m
    have := h₀ _ a (fun c i b x cl g => st c i _ _ cl (.old _ _ g)) fun j => fine ▸ (q j).1
    exact ⟨this.1, this.2.1⟩
  have all := all_rounds (N := 27) (X := fun n D => ∃ l, (∀ x ∈ l, joining x.2 = none) ∧ ∀ m, let c₀ := after (tableWith fineTable f s m) l₀ start; Runs U S.key c₀ n D (told (tableWith fineTable f s m) l c₀))
    (fun n hn D j hD ⟨l, hl, h⟩ => by
      by_cases hj : j ∈ new
      swap
      · exact ⟨l, hl, fun m => (h m).same fun i => by by_cases e : i = j; exacts [by rw [e, lev, lev, if_neg hj, if_neg hj], lev_other e]⟩
      refine ⟨l ++ [(j, moveAt U n j)], fun x m => (List.mem_append.1 m).elim (hl x) fun m => by
        rw [List.mem_singleton.1 m]; dsimp only; unfold moveAt; split_ifs <;> rfl, fun m => ?_⟩
      obtain ⟨a, q, -, st⟩ := tb m
      have h := h m
      dsimp only at h ⊢
      generalize after (tableWith fineTable f s m) l₀ start = c₀ at h ⊢
      rw [told_append, told_cons]
      generalize told (tableWith fineTable f s m) l c₀ = c at h ⊢
      obtain ⟨u, w, e, cl⟩ := st c j _ _ h.clear (h.tells hD hj bt.home)
      have dk := h.desk j hj; rw [lev, if_pos hj, lvl_out hD] at dk
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves bt ph hj formNext (q j).1 (q j).2 hn dk
      show Runs U S.key c₀ n _ (eval _ (rule.answer (.step j 0 (moveAt U n j)) c)).2
      rw [e]
      exact h.step hD hj cl d₁ d₂ d₃ d₄ d₅)
    (fun n _ ⟨l, hl, h⟩ => ⟨l, hl, fun m => (h m).same fun j => by rw [lev, lev, lvl_next]⟩) ⟨[], nofun, fun m => (first m).runs⟩ 27 le_rfl
  obtain ⟨l, hl, h⟩ := all
  let j₀ : Sit := ⟨0, by decide⟩; let j₁ : Sit := ⟨3, by decide⟩
  refine ⟨Tri, site, kem, fineTable, f, s, l₀.map (fun x => (x.1, .inr x.2)) ++ l, S.key, 1, 1, [], two, σ, α, α', MoulinMajority.Witness.trio_ok 2,
    fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), even_codes.1, even_codes.2, MoulinMajority.ByteMove.Wit.plain_fail, by rw [home]; decide,
    by rw [home]; exact ⟨j₀, by decide⟩, ⟨j₁, by decide⟩, α0.trans α0'.symm, fun m => ?_⟩
  have eV : (eval (tableWith fineTable f s m) ((telling kem (l₀.map (fun x => (x.1, .inr x.2)) ++ l)).serve ruleV.answer start)).2 = told (tableWith fineTable f s m) l (after (tableWith fineTable f s m) l₀ start) :=
    (toldV_append ..).trans (by rw [(firstV m).1]; exact same_of _ _ _ fun x u z v => by rw [hl x u] at v; cases v)
  have eS : (eval (tableWith fineTable f s m) ((telling kem (l₀.map (fun x => (x.1, .inr x.2)) ++ l)).serve rule.answer start)).2 = told (tableWith fineTable f s m) l (after (tableWith fineTable f s m) l₀ start) :=
    (told_append ..).trans (by rw [told_bids])
  refine ⟨_, memV _ _, by rw [show eval (tableWith fineTable f s m) (Prog.serve ruleV.answer _ start) = _ from Prod.ext (Subsingleton.elim ..) (eV.trans eS.symm)]; exact (tb m).choose_spec.2.1 _, ?_⟩
  have h := h m; have h₀ := first m; have hr := (firstV m).2
  rw [eV]
  clear eV eS
  dsimp only at h ⊢
  generalize after (tableWith fineTable f s m) l₀ start = c₀ at h h₀ hr ⊢
  have sf := told_suffix (tableWith fineTable f s m) l c₀
  generalize told (tableWith fineTable f s m) l c₀ = c at h sf ⊢
  have hand : Handover (seen c) S.key 1 one := by
    obtain ⟨b, i, r, x, y, n, b', k, e, v⟩ := (uk ▸ h₀ : Handed' S.key _ S.v U.v c₀).handover home hr
    obtain ⟨z, ez⟩ := sf
    exact ⟨z ++ b, i, r, x, y, n, b', k, by rw [← ez, e, List.append_assoc], v⟩
  rw [← uk]
  have lv (j) (u : j ∈ new) : lev 27 ∅ j = 27 := by rw [lev, if_pos u, lvl_out (notMem_empty j)]
  have ran {t rid} (v : Ran (seen c) t rid) : t = tK ∧ rid = 0 ∨ t = tH S.key ∧ rid = one ∨ t = tB U.key ∧ rid = two := let ⟨_, _, _, _, _, _, m, e⟩ := v; (h.marks _ _ _ _ _ m).2 _ e
  have clean (j) : ¬ (seen c).Corrupt j := fun u => by
    obtain ⟨e, u, w⟩ := List.mem_map.1 u
    obtain ⟨e', u', rfl⟩ := List.mem_map.1 u
    cases e' with
    | step => cases w
    | corrupt => cases w; exact h.clear.clean _ u'
  have stored {k} : Named (seen c₀).events k → Stored (seen c) k := fun ⟨i, r, x, y, n, u, v, _⟩ => ⟨i, r, x, y, n, h.kept u, v⟩
  have one' (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have bu : Budget (seen c) := fun t rid v => by
    rcases ran v with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), clean _, (h.line _).1 _⟩, ⟨j₀, mem_union_left _ (show j₀ ∈ Tri.members 0 by decide), clean _, (h.line _).1 _⟩,
      ⟨j₁, show j₁ ∈ new by decide, clean _, (h.line _).1 _⟩]
  have ca : Capped (seen c) := ⟨⟨one' _ 0 fun y ⟨_, v⟩ => (ran v).elim (·.2) (·.elim (nomatch ·.1) (nomatch ·.1)), one' _ one fun y ⟨_, _, _, v⟩ => (ran v).elim (nomatch ·.1) (·.elim (·.2) (nomatch ·.1))⟩,
    fun _ _ _ _ _ _ v => (h.marks _ _ _ _ _ v).1.elim nofun (nomatch ·.1), h.trusted⟩
  have no : ¬ Excused (seen c) S.key [0] := fun ⟨key', P, ts, _, _, _, big, ap⟩ => by
    obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) big)
    obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
    exact (h.marks _ _ _ _ _ m).1.elim nofun fun v => by have := v.1; simp [asked] at this
  have val (msg) : fixed fineTable (do KeyOnly.accepts hash 55 (S.key.pk (← call (Ora.a S.key.rho))) msg σ) = .pure True := by
    have := ph.valid msg; rwa [show ({ U₀ with BW := BW, qW := qW, σ := σ } : Sequel).key = _ from uk] at this
  choose z hz using fun j (u : j ∈ new) => h.second j (by rw [lv j u]; omega)
  refine ⟨⟨one, code_one.symm, hand⟩, bu, ca, stored h₀.old, stored h₀.moved, fun ⟨i, _, x, u, y, v, _, w⟩ => w ((h.clear.made i x u).trans (h.clear.made i y v).symm),
    fun ⟨i, _, x, u, y, v, q, w⟩ => w ((h.clear.tops i x u).trans (q ▸ (h.clear.tops i y v).symm)), fun i u => ?_, fun i u => ?_,
    ⟨U.key, new, [0], stored h₀.moved, by rw [uk], by rw [uk], by rw [bt.home], by rw [bt.home]; decide, fun j u => ⟨j, rfl, 0, h.approved j (by rw [lv j (mem_sdiff.1 u).1]; omega)⟩⟩,
    ⟨fun j => if u : j ∈ new then _ ++ z j u else [], _, fun i u => ⟨by dsimp only; rw [dif_pos u]; exact hz i u, h.sixth i (by rw [lv i u]; omega)⟩,
      ph.signed _ _ (fun j u => ⟨_, dif_pos u⟩) fun _ _ => rfl⟩, val _, [0], List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, nofun⟩⟩⟩⟩⟩
  · rw [home] at u ⊢
    obtain ⟨κ, w⟩ := h₀.held i u
    refine ⟨_, List.mem_map.2 ⟨(zeros 64, S.key, S.v i, κ), ?_, rfl⟩, rfl, li i u⟩
    show _ ∈ (c.state i).1.1.2.named
    rw [h.rest i ((by decide : ∀ i ∈ Tri.members 0, i ∉ new) i u)]; exact w
  · obtain ⟨κ, w⟩ := (h.desk i u).named
    exact ⟨_, List.mem_map.2 ⟨(zeros 64, U.key, U.v i, κ), by show _ ∈ (c.state i).1.1.2.named; rw [w]; exact .head _, rfl⟩, rfl, (congrFun e₂ i).trans (li' i u)⟩
  all_goals
    show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
    rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, fixed_through _ fineTable _ fun _ => rfl]
    erw [val [0]]
    rw [PMF.pure_bind]
  · exact congrArg PMF.pure (eq_true ⟨trivial, stored h₀.old, no, bu, ca⟩)
  · exact congrArg PMF.pure (eq_true ⟨trivial, stored h₀.old, fun ⟨k, P, ts, a, b, _, c⟩ => no ⟨k, P, ts, a, b, c⟩, bu, ca⟩)
  · exact congrArg PMF.pure (eq_true ⟨trivial, stored h₀.old, no, bu, ca.1⟩)
  · exact congrArg PMF.pure (eq_true ⟨trivial, stored h₀.old, fun ⟨k, P, ts, a, b, _, c⟩ => no ⟨k, P, ts, a, b, c⟩, bu, ca.1⟩)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
