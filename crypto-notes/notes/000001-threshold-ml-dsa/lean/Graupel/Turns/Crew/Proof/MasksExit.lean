import Graupel.Turns.Crew.Proof.MasksEntry
/-! # Graupel by turns: from the late world of the box to the game that draws masked openers first -/
noncomputable section
namespace Graupel.Turns.Crew.Masks
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_then map_then then_map map_twice then_assoc)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β : Type}

/-! ## The late world, with masks as calls of their own -/
def lift (p : Here β) : Prog Flip Flip.Ans β := p.via fun c => call (Sum.inl c)
theorem lift_plain (p : Here β) : (lift p).via plain = p := (via_twice ..).trans ((congrArg p.via (funext fun _ => via_call ..)).trans (via_self p))
def hostF (ω : Start F Z) : (x : Ask F Z C) → List Piece → Prog Flip Flip.Ans (x.Ans F Z C × List Piece)
  | .inl c, s => lift ((Sealed.host (box F Z C) true true ω c s).via route)
  | .inr y, s => (·, s) <$> call (R := Flip.Ans) (Sum.inr y)
variable (C) in
def whole (aim : Aim F Z α) (A : Adversary F Z α) : Prog Flip Flip.Ans Bool :=
  lift (opening F Z C oraCell) >>= fun ω => (caller (C := C) aim A ω).serve (hostF ω) [] >>= fun r => pure r.1
theorem leave (aim : Aim F Z α) (A : Adversary F Z α) : (Sealed.game (box F Z C) true true).chance (fun ω => (caller aim A ω).via down) ≤
    (lazy Cells.dist ((whole C aim A).via plain) (fun _ => none) true).toReal := by
  rw [Sealed.game, chance_on, ← lazy_route]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  rw [fixed_route, whole, Hop.via_bind, lift_plain, fixed_bind, bind_true]
  refine (fixed_play ..).trans_le ?_
  rw [start_eq]
  refine avg_le_avg fun ω _ => ?_
  rw [Hop.via_bind, Hop.via_serve, serve_via]
  refine (fixed_run _ _ (fun b _ => pure b) ..).trans_le (le_of_le_of_eq ?_ (fixed_run _ _ (fun b _ => pure b) ..).symm)
  refine val_le_rel (fun s t => s = (ω, t)) (fun a _ _ _ => le_of_eq (b := fixed g (pure a) true) rfl) (fun x s t G G' e le => ?_) _ _ _ rfl
  subst e
  rcases x with c | ⟨x, r⟩
  · rw [down, serve_call, hostF, lift_plain, fixed_route, fixed_map, avg_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl
  · exact (avg_pure ..).trans_le ((le _ _ _ rfl).trans_eq (avg_pure ..).symm)

/-! ## Both hosts as one -/
def both (ω : Start F Z) (x : Ask F Z C) (u : List Piece × Flips) : Here (x.Ans F Z C × List Piece × Flips) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (hostF ω x u.1).serve flip u.2
variable (g : (c : Cells) → c.Ans) (ω : Start F Z)
def Apart' (c : Cells) : Prop := ∀ x, c ≠ ownAt x
theorem flip_still {p : Here β} (h : Only Apart' p) (f : Flips) : fixed g ((lift p).serve flip f) = (fixed g p).map (·, f) := by
  rw [lift, serve_via, fixed_still g (r := call) (fun c no => ?_) h, via_self]
  rw [serve_call]
  rcases c with _ | (_ | _ | ⟨x, a⟩) | _ <;> first | exact (PMF.pure_map (·, f) _).symm | exact (no (x, a) rfl).elim
theorem both_other (z u) : fixed g (both (C := C) ω (.inl (.other z)) u) = .pure (boxed g (.other z), u) := by
  rcases z with _ | _ <;> rfl
theorem both_piece (c l f) : fixed g (both (C := C) ω (.inl (.piece c)) (l, f)) = .pure (pieceOf g c, c :: l, f) := rfl
theorem both_mask (x r l f) : fixed g (both (C := C) ω (.inr (x, r)) (l, f)) =
    .pure ((f x).elim (g (ownAt x)) fun h => xor r (xor (g (ownAt x)) h), l, update f x (some ((f x).getD r))) := rfl
theorem both_ask (k x l f) : fixed g (both (C := C) ω (.inl (.ask k x)) (l, f)) =
    if Sealed.Shown (box F Z C) ω l x ∧ (box F Z C).key ω x (pieceOf g) = some k then
      .pure (xor (g (ownAt x)) ((f x).getD 0), l, update f x (some ((f x).getD 0)))
    else .pure (g (.inr (.inl (.base ⟨x.1, x.2, k⟩))), l, f) := by
  rw [both, hostF, Sealed.host]
  by_cases s : Sealed.Shown (box F Z C) ω l x
  swap; · rw [if_neg fun h => s h.2, if_neg fun h => s h.1]; rfl
  have only : Only Apart' ((Sealed.look (box F Z C) ω x).via route) := by
    refine Only.via (P := fun c => ∃ d, c = .piece d) ?_ ?_
    · refine Only.map (only_mapM (fun d => ?_) _)
      exact Only.map (only_call ⟨d, rfl⟩)
    · rintro _ ⟨d, rfl⟩
      exact Only.map (only_call nofun)
  rw [if_pos ⟨rfl, s⟩, then_map, Hop.via_bind, lift, Hop.via_bind, serve_then, fixed_map, fixed_bind]
  erw [flip_still g only, fixed_route, fixed_look]
  rw [PMF.pure_map, PMF.pure_bind]
  by_cases e : (box F Z C).key ω x (pieceOf g) = some k
  · rw [if_pos e, if_pos ⟨s, e⟩]; exact PMF.pure_map ..
  · rw [if_neg e, if_neg fun h => e h.2]; exact PMF.pure_map ..
/-- A host under a host, read on other states. -/
theorem serve_under {Q Q₁ Y σ τ ρ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {V : Y → Type} {h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)}
    {H : (x : Q₁) → τ → Prog Y V (R₁ x × τ)} {h' : (x : Q) → ρ → Prog Y V (R x × ρ)} (π : ρ → σ) (π' : ρ → τ)
    (e : ∀ x r, (h x (π r)).serve H (π' r) = (fun y => ((y.1, π y.2), π' y.2)) <$> h' x r) (p : Prog Q R β) (r : ρ) :
    (p.serve h (π r)).serve H (π' r) = (fun y => ((y.1, π y.2), π' y.2)) <$> p.serve h' r := by
  induction p generalizing r with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b r)
  | ask x k ih =>
    refine (serve_then H (h x (π r)) _ _).trans ?_
    rw [e, map_then]
    exact (congrArg _ (funext fun y : R x × ρ => ih y.1 y.2)).trans (then_map ..).symm

/-! ## The steps -/
/-- The same pieces were sent, the same strings were read, and they hide the same openers. -/
structure Same (u : List Piece × Flips) (v : Late) : Prop where
  sent : ∀ c, c ∈ u.1 ↔ c ∈ v.sent
  touched : ∀ x, x ∈ v.touched ↔ (u.2 x).isSome
  hides : ∀ x : Spot, v.hides x.1 x.2 = (u.2 x).getD 0
theorem Same.opened {l l' f f' v} (same : Same (l, f) v) (ses : Session) {new : List Piece} (sent : ∀ c, c ∈ l' ↔ c ∈ new ∨ c ∈ l)
    {I : Finset Attempt} {taken : ByAttempt (Kept E)} (full : ∀ a, (taken a).isSome ↔ a ∈ I)
    (at' : ∀ a, f' (ses, a) = (taken a).elim (f (ses, a)) fun k => some ((f (ses, a)).getD k.opener))
    (off : ∀ x, (∀ a, (ses, a) ≠ x) → f' x = f x) {signers} : Same (l', f') ⟨signers, new ++ v.sent, I.toList.map (ses, ·) ++ v.touched,
      update v.hides ses fun a => if (ses, a) ∈ v.touched then v.hides ses a else (taken a).elim (v.hides ses a) (·.opener)⟩ := by
  have touched (x) : x ∈ v.touched ↔ (f x).isSome := same.touched x
  have hides (y a) : v.hides y a = (f (y, a)).getD 0 := same.hides (y, a)
  refine ⟨fun c => (sent c).trans (List.mem_append.trans (or_congr_right (same.sent c).symm)).symm, fun ⟨y, a⟩ => ?_, fun ⟨y, a⟩ => ?_⟩ <;>
    dsimp only <;> by_cases e : y = ses
  · subst e
    have := full a
    simp only [List.mem_append, List.mem_map, mem_toList, touched, at', Prod.mk.injEq, true_and, exists_eq_right, ← full]
    cases taken a <;> simp
  · rw [off _ fun i u => e (congrArg Prod.fst u).symm, List.mem_append, touched]
    exact or_iff_right fun m => let ⟨_, _, u⟩ := List.mem_map.1 m; e (congrArg Prod.fst u).symm
  · subst e
    simp only [update_self, at', hides, touched]
    cases f (y, a) <;> cases taken a <;> rfl
  · rw [off _ fun i u => e (congrArg Prod.fst u).symm, update_of_ne e, hides]
theorem gate_both (p view j k l f) : fixed g (((gateValue p view j k).via (answersD p)).serve (both (C := C) ω) (l, f)) =
    .pure (gateAt F C p (pieceOf g) view j k, (if j ∈ C then none else some (gatePiece p view j k)).toList ++ l, f) := by
  rw [gateValue, via_call, gateAt]
  simp only [answersD, routed, keyed]
  split_ifs <;> rfl
theorem approval_both (p rid S μ j k l f) : fixed g (((approvalValue p rid S μ j k).via (answersD p)).serve (both (C := C) ω) (l, f)) =
    .pure (approvalAt F C p (pieceOf g) rid S μ j k,
      (if j ∈ C then none else some (Piece.approval (approvalOf p rid S μ j k))).toList ++ l, f) := by
  rw [approvalValue, via_call, approvalAt]
  simp only [answersD, routed]
  split_ifs <;> rfl
theorem among_both {p D} {c : Party → Code E Key} {v : Party → Key} {new : Party → Piece} (f : Flips)
    (e : ∀ j l, fixed g (((c j).via (answersD p)).serve (both (C := C) ω) (l, f)) =
      .pure (v j, (if j ∈ C then none else some (new j)).toList ++ l, f)) (l) :
    ∃ l', fixed g (((among D c).via (answersD p)).serve (both (C := C) ω) (l, f)) = .pure (listed D v, l', f) ∧
      ∀ d, d ∈ l' ↔ d ∈ (D \ C).toList.map new ∨ d ∈ l := by
  rw [among, via_each]
  obtain ⟨l', a, b⟩ := each_grows g (h := both (C := C) ω) (f := fun j => (if j ∈ D then some <$> c j else pure none).via (answersD p))
    (v := listed D v) (new := fun j => if j ∈ D ∧ j ∉ C then some (new j) else none) f (fun j l => by
      by_cases m : j ∈ D
      · rw [if_pos m, Hop.via_map, serve_map, fixed_map, e, PMF.pure_map, listed, if_pos m]
        by_cases u : j ∈ C <;> simp [m, u]
      · rw [if_neg m, listed, if_neg m, if_neg fun h => m h.1]; rfl) l
  refine ⟨l', a, fun d => (b d).trans (or_congr_left ?_)⟩
  simp only [List.mem_map, mem_toList, mem_sdiff, Option.ite_none_right_eq_some, Option.some.injEq]
/-- A call of a step that is not the first online round. -/
def Quiet (i : Party) : Call E ⊕ Extra → Prop | .inl y => Usual i y | .inr _ => False
theorem usual_both (p : Secrets) (i) (u) (x) (h : Quiet i x) : fixed g ((answersD p x).serve (both (C := C) ω) u) =
    (fixed g (answers F C true p x)).map (·, u) := by
  rcases x with (z | y | ⟨j, y⟩) | q
  · exact (PMF.pure_map (·, u) _).symm
  · exact (PMF.pure_map (·, u) _).symm
  · simp only [answers, answersD, routed, keyed]
    split_ifs
    · exact (PMF.pure_map (·, u) _).symm
    rcases y with _ | _ | ⟨_, _, m, _⟩
    exacts [(PMF.pure_map (·, u) _).symm, h.elim, by cases m <;> exact (PMF.pure_map (·, u) _).symm]
  · exact h.elim
theorem below_pure {γ δ : Type} {Rel : γ → δ → Prop} {a b} (h : Rel a b) : Below' Rel (.pure a) (.pure b) := fun G G' le => by
  rw [avg_pure, avg_pure]; exact le _ _ h
theorem act_both {s : State E} {u v} (same : Same u v) (r x) (no : ∀ y, x = .other y → NoSign y) :
    Below' (fun a b => a.1 = b.1 ∧ a.1.2.secrets = s.secrets ∧ Same a.2 b.2)
      (fixed g ((actD r x s).serve (both (C := C) ω) u)) (fixed g (Late.act F Z C false r x s v)) := by
  obtain ⟨l, f⟩ := u
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [actD, openD, Late.act, Late.opening]
    cases s.run r <;> rcases s.batch rid with _ | _ | ⟨t, view, x, kept⟩ | _ <;> try exact below_pure ⟨rfl, rfl, same⟩
    dsimp only
    split_ifs with ok
    swap; · exact below_pure ⟨rfl, rfl, same⟩
    let μ := muAt g s.secrets.table.pk msg
    let ses : Session := ⟨F.hash (.request view I (code S ++ μ)), s.secrets.id, rid, t.signers, S, μ⟩
    obtain ⟨l', a, sent⟩ := among_both g ω (D := t.signers.erase s.secrets.id) f (fun j l => gate_both g ω s.secrets ses.view j j l f) l
    obtain ⟨f', b, at', off⟩ := each_local g (h := both (C := C) ω) (ι := fun a : Attempt => (ses, a)) (fun _ _ e => congrArg Prod.snd e)
      (f := fun a => (if a ∈ I then kept a else none).elim (pure none) fun k =>
        some <$> call (R := Ask.Ans F Z C) (Sum.inr ((ses, a), k.opener)))
      (v := fun a w => (if a ∈ I then kept a else none).map fun k => w.elim (g (ownAt (ses, a))) fun h => xor k.opener (xor (g (ownAt (ses, a))) h))
      (new := fun a w => (if a ∈ I then kept a else none).elim w fun k => some (w.getD k.opener)) l' (fun a f => by
        cases (if a ∈ I then kept a else none)
        · exact congrArg (fun w => PMF.pure (none, l', w)) (update_eq_self ..).symm
        · rfl) f
    simp only [serve_then, fixed_bind, fixed_map]
    rw [show fixed g ((digest (fun y => oraD (C := C) (.inl (.H y))) s.secrets.table.pk msg).serve (both ω) (l, f)) = .pure (μ, l, f) from rfl,
      show fixed g (digest (fun y => oraCell (.H y)) s.secrets.table.pk msg) = .pure μ from rfl, PMF.pure_bind, PMF.pure_bind,
      a, PMF.pure_bind, b, PMF.pure_bind, fixed_among g (fixed_gate g true s.secrets _ · _), PMF.pure_bind,
      fixed_each g (v := fun a => (if a ∈ I then kept a else none).map fun k => if (ses, a) ∈ v.touched then
        xor k.opener (xor (g (ownAt (ses, a))) (v.hides ses a)) else g (ownAt (ses, a)))
        fun a => by cases (if a ∈ I then kept a else none) <;> rfl, PMF.pure_bind, fixed_pure, PMF.pure_map]
    refine below_pure ⟨congrArg (fun m => (Output.openers _ _ m _, _)) (funext fun a => congrArg (Option.map · _) (funext fun k => ?_)),
      rfl, same.opened ses (fun c => sent c) (taken := fun a => if a ∈ I then kept a else none) (fun a => ?_) at' off⟩
    · have touched : (ses, a) ∈ v.touched ↔ (f (ses, a)).isSome := same.touched _
      rw [show v.hides ses a = (f (ses, a)).getD 0 from same.hides (ses, a)]
      simp only [touched]
      cases f (ses, a) <;> rfl
    · by_cases m : a ∈ I
      · simp [m, ok.2.2.2 a m]
      · simp [m]
  · rw [actD, step, Late.act, Late.approval]
    split_ifs
    swap; · exact below_pure ⟨rfl, rfl, same⟩
    let μ := muAt g s.secrets.table.pk msg
    obtain ⟨l', a, sent⟩ := among_both g ω (D := D) f (fun j l => approval_both g ω s.secrets rid S μ j j l f) l
    simp only [Hop.via_bind, Hop.via_map, serve_then, serve_map, fixed_bind, fixed_map]
    rw [show fixed g (((old (digest shake s.secrets.table.pk msg)).via (answersD (C := C) s.secrets)).serve (both ω) (l, f)) =
        .pure (μ, l, f) from rfl, show fixed g (digest (fun y => oraCell (.H y)) s.secrets.table.pk msg) = .pure μ from rfl,
      PMF.pure_bind, PMF.pure_bind, a, PMF.pure_map, fixed_among g (fixed_approval g true s.secrets _ _ _ · _), PMF.pure_bind,
      fixed_pure, PMF.pure_map]
    exact below_pure ⟨rfl, rfl, fun c => (sent c).trans (List.mem_append.trans (or_congr_right (same.sent c).symm)).symm,
      same.touched, same.hides⟩
  · rw [actD, Late.act, if_neg nofun, serve_via, fixed_still g (usual_both g ω _ s.secrets.id _) (p := step Z s r (.other x))
      (Only.map ((usual_step s r (no x rfl)).via fun y h => only_call (P := Quiet s.secrets.id) (x := .inl y) h)), fixed_map]
    exact below_of_eq rfl fun b m => ⟨rfl, mem_fixed (Proof.Text.leaves_via (step_secrets s r (.other x)) _) g b m, same⟩
theorem ora_both {w s u v} (st : Steady ω C w s) (same : Same u v) (z) : Below' (fun a b => a.1 = b.1 ∧ Same a.2 b.2)
    (fixed g ((oraD z).serve (both (C := C) ω) u)) (fixed g (Late.answer F C z s v)) := by
  obtain ⟨l, f⟩ := u
  rcases z with z | q
  · exact below_pure ⟨rfl, same⟩
  rw [oraD, serve_call, both_ask, Late.answer]
  dsimp only
  obtain ⟨sec, id⟩ := st.2 q.session.party
  by_cases bad : q.session.party ∈ C
  · rw [if_neg fun h => by simp [bad] at h, if_neg fun h => h.1 bad]; exact below_pure ⟨rfl, same⟩
  have shown : Sealed.Shown (box F Z C) ω l (q.session, q.attempt) ↔ v.Open C (s q.session.party).secrets.handle q.session := by
    simp only [Sealed.Shown, Late.Open, if_neg bad, mem_pieces, same.sent, needs, sec, gatePiece, approvalOf, id, Set.mem_ofPred_eq]
  simp only [shown, bad, if_false, not_false_iff, true_and, Option.some.injEq, ← sec]
  by_cases op : v.Open C (s q.session.party).secrets.handle q.session
  swap; · rw [if_neg fun h => op h.1, if_neg op]; exact below_pure ⟨rfl, same⟩
  rw [if_pos op, fixed_bind, fixed_keys, PMF.pure_bind]
  by_cases e : keysAt F C (s q.session.party).secrets (pieceOf g) q.session = q.keys
  swap; · rw [if_neg fun h => e h.2, if_neg e]; exact below_pure ⟨rfl, same⟩
  rw [if_pos ⟨op, e⟩, if_pos e]
  refine below_pure ⟨congrArg (xor _) (same.hides (q.session, q.attempt)).symm, same.sent, fun y => ?_, fun y => ?_⟩ <;>
    by_cases u : y = (q.session, q.attempt)
  · subst u; simp
  · simp [u, same.touched]
  · subst u; simpa using same.hides (q.session, q.attempt)
  · simpa [u] using same.hides y
theorem arrive (aim : Aim F Z α) (A : Adversary F Z α) : (lazy Cells.dist ((whole C aim A).serve flip (fun _ => none) >>= fun r => pure r.1)
    (fun _ => none) true).toReal ≤ (late F Z C aim false).chance A := by
  refine le_of_le_of_eq ?_ (chance_on ..).symm
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.Text.lazy_of_fixed _ fun g => ?_)
  have only : Only Apart' (opening F Z C oraCell) := Only.map ((only_true _).via fun _ _ => only_call nofun)
  rw [whole, serve_then, then_assoc, fixed_bind, bind_true, flip_still g only, avg_map]
  refine le_of_le_of_eq (avg_le_avg fun ω m => ?_) (fixed_play ..).symm
  let ora := fun z (_ : Party → State E) (v : Unit × List Piece × Flips) => (fun y => (y.1.1, y.1.2, y.2)) <$>
    ((·, v.1) <$> oraD (F := F) (Z := Z) (C := C) z).serve (both ω) v.2
  let act := fun r x s (_ : Party → State E) (v : Unit × List Piece × Flips) => (fun y => (y.1.1, y.1.2, y.2)) <$>
    ((·, v.1) <$> actD (F := F) (Z := Z) (C := C) r x s).serve (both ω) v.2
  have e : ((caller (C := C) aim A ω).serve (hostF ω) [] >>= fun r => pure r.1).serve flip (fun _ => none) >>= (fun r => pure r.1) =
      (A ω.1).serve (hosting F Z ora act) (ω.2, (), [], fun _ => none) >>= fun r =>
        (verdictD (C := C) aim r.1 r.2.1.log).serve (both ω) r.2.2.2 >>= fun y => pure y.1 := by
    rw [serve_then, serve_serve_pair, map_then, then_assoc, caller, serve_then, then_assoc]
    erw [serve_under (h' := hosting F Z ora act) (fun c => (c.1, c.2.1)) (·.2.2) (fun x c => hosting_serve F Z _ _ _ x c.1 c.2.1 c.2.2)
      (A ω.1) (ω.2, (), [], fun _ => none), map_then]
    rfl
  refine (congrArg (fixed g · true) e).trans_le ((fixed_run _ _ (fun a (c : Conf F Z × Unit × List Piece × Flips) =>
    (verdictD (C := C) aim a c.1.log).serve (both ω) c.2.2 >>= fun y => pure y.1) ..).trans_le
    (le_of_le_of_eq ?_ (fixed_run _ _ (fun a (c : Conf F Z × Late) => verdict F Z aim a c.1.log) ..).symm))
  refine val_le_rel (fun c c' => c.1.log = c'.1.log ∧ c.1.state = c'.1.state ∧ Steady ω C c.1.log c.1.state ∧ Same c.2.2 c'.2)
    (fun a c c' h => ?_) (hosting_le F Z g g (fun w s (u : Unit × List Piece × Flips) s' v => s = s' ∧ Steady ω C w s ∧ Same u.2 v) (fun _ _ _ _ _ _ _ h _ => h.1 ▸ rfl)
      (fun w s u s' v z h G G' le => ?_)
      (fun w s u s' u' i r x h _ _ => ⟨h.1, ⟨fun j m => List.mem_cons_of_mem _ (h.2.1.1 j m), h.2.1.2⟩, h.2.2⟩)
      fun w s u s' v i r x y h ok hx G G' le => ?_) _ _ _
    ⟨rfl, rfl, steady_start g _ ω m, fun _ => Iff.rfl, fun _ => by simp [Late.start], fun _ => rfl⟩
  · rw [← h.1, verdict, verdictD, serve_map, map_then, serve_via, fixed_bind, bind_true,
      fixed_still g (h := fun y s => (oraD (.inl (.H y))).serve (both (C := C) ω) s) (s := c.2.2) (r := fun y => oraCell (.H y))
        (fun y _ => (PMF.pure_map (·, c.2.2) _).symm) (only_true _), avg_map, fixed_map, map_true]
    refine avg_le_avg fun b _ => ?_
    show PMF.pure (decide b) true ≤ indB (decide b)
    cases decide b <;> simp [indB]
  · obtain ⟨rfl, st, same⟩ := h
    simp only [ora, serve_map, fixed_map, avg_map]
    exact ora_both g ω st same z _ _ fun a b e => le _ _ ⟨e.1, rfl, st, e.2⟩
  · obtain ⟨rfl, st, same⟩ := h
    simp only [act, serve_map, fixed_map, avg_map]
    exact act_both g ω same r y (fun _ e => input_noSign Z (e ▸ hx)) _ _ fun a b e =>
      le _ _ ⟨congrArg Prod.fst e.1, congrArg (update s i ·.2) e.1, st.step _ i e.2.1, e.2.2⟩
end Graupel.Turns.Crew.Masks
namespace Graupel.Turns.Crew
open Masks
theorem masks : Masks := fun near _ F Z C _ aim A qH _ h => by
  have a := Masks.entry (C := C) aim A
  have b := (near (box F Z C) (1 / 2 ^ 256) _ qH (by positivity) (box_fits F Z C) (caller_calls aim fun x => (h x).1)).1
  have c := leave (C := C) aim A
  rw [flip_eq _ _ _ (fun _ => none) ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩] at c
  have d := arrive (C := C) aim A
  rw [mul_one_div] at b
  exact a.trans (b.trans (add_le_add_left (c.trans d) _))
end Graupel.Turns.Crew
