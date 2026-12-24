import LargeTables.Proof.Many.Tools
import LargeTables.Proof.Join.Runs.Ports

/-! # Forms of a turn -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

open MoulinCores.Run.Swap (serve_quiet)
variable {Q Z γ : Type} {A : Q → Type} {B : Z → Type}
variable (F) in
abbrev Bare := F.Code Empty fun _ => Unit
def embC : (c : ((Empty ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings) → F.Code Q A (Two (Two (Two (fun _ => Unit) fun _ => Out) Table.Val) Wire.Table.Val c)
  | .inl (.inl (.inl e)) => e.elim | .inl (.inl (.inr z)) => hashed z | .inl (.inr z) => look z | .inr z => Wire.look z
def emb (x : Bare F α) : F.Code Q A α := x.via embC
variable (F) in
def nil : Ports F Empty (fun _ => Unit) Empty ℕ fun _ => Unit := ⟨fun _ _ => pure (), fun _ => pure none, fun _ _ _ => pure none, fun _ _ => pure none, fun z => z.elim⟩
theorem emb_look (z : F.Table) : (emb (look z) : F.Code Q A _) = look z := via_call ..
theorem emb_list (h : F.Home) (j l o₁ o₂ y) : (h.list C j l o₁ o₂ y : F.Code Q A _) = emb (h.list C j l o₁ o₂ y) := by
  simp only [Home.list, emb, via_bind, via_each, via_ite, via_pure, look, via_call, embC]
variable (E : Ports F Q A Z γ B) (M : Mat) (own : p.Party → PMF F.setting.Priv) (last : F.setting.Outs → p.Party → F.Entries) (h : F.Home)
theorem take_eq (j a y) : turn C C' N E none M own last ν (.take j a y) h = emb (turn C C' N (nil F) none M own last ν (.take j a y) h) := by
  simp only [turn]
  split
  · simp only [emb, via_bind, via_each, via_ite, via_pure, look, via_call, embC]
    refine congrArg _ (funext fun t => ?_)
    split_ifs <;> first | rfl | exact emb_list ..
  · rfl
theorem move_eq (x) : turn C C' N E none M own last ν (.move x) h = emb (turn C C' N (nil F) none M own last ν (.move x) h) := by
  have k (x : Wire.Move F.rings) : (fun r => (r.1, { h with desk := r.2 })) <$> (h.desk.move C N hashed ν x : F.Code Q A _) =
      emb ((fun r => (r.1, { h with desk := r.2 })) <$> h.desk.move C N hashed ν x) := by
    rw [emb, via_map, Wire.via_move embC (fun _ => rfl)]
    congr 2
  rcases x with _ | _ | _ | _ | x
  iterate 4 exact k _
  cases x <;> first | exact k _ | rfl
theorem weights_eq (g) : turn C C' N E none M own last ν (.weights g) h = emb ((·, h) <$> look (.weights g)) := by
  simp only [turn, emb, via_map, look, via_call, embC]
/-- What a holder does with a result. -/
def after (j : p.Party) (n : ℕ) (o : F.Order) (r : Option (F.Dg × F.setting.Outs)) : Bare F (Option F.Sent × F.Home) :=
  match r, o, h.stage j with
  | some r, .first, .joined => h.list C j { number := 1, first := r.1 } r.2 (fun _ _ => none) (firstList r.2)
  | some r, .second .., .second l o₁ => do h.list C j { l with number := 2, second := some r.1 } o₁ r.2 (secondList o₁ r.2 (← look (.weights r.1)))
  | some r, _, .stored _ => pure (none, { h with
      runs := put (G := F.setting) h.runs j n none
      desk := { h.desk with
        book := (o.items r.1).foldl (fun B y => Wire.still C N B (.hold j y)) h.desk.book
        mine := update h.desk.mine j (learn (h.desk.mine j) r.1 r.2 o) } })
  | _, _, _ => pure (none, h)
theorem collect_eq (j n) : turn C C' N E none M own last ν (.collect j n) h =
    (h.runs j n).elim (pure (none, h)) fun o => port (E.result j n) >>= fun r => emb (after C N h j n o r) := by
  simp only [turn]
  cases h.runs j n with
  | none => rfl
  | some o =>
    simp only [Option.elim]
    refine congrArg _ (funext fun r => ?_)
    unfold after
    generalize h.stage j = st
    rcases r with _ | r <;> cases o <;> cases st <;> first | rfl | exact emb_list .. | skip
    simp only [emb, via_bind, look, via_call, embC]
    exact congrArg _ (funext fun _ => emb_list ..)
/-- The memory after a start. -/
def started (j : p.Party) (o : F.Order) (next : F.Stage) (b : Bool) : F.Home :=
  if b then { h.at j next with runs := put (G := F.setting) h.runs j (h.salts j) (some o) } else h
theorem start_eq (j x) : turn C C' N E none M own last ν (.start j x) h = ((h.stage j).next x.1).elim (pure (none, h)) fun next =>
    (if x.1 = .first then sample (own j) else pure 0) >>= fun a => (fun b => (b, started h j x.1 next b.isSome)) <$> port (E.start j x a) := by
  simp only [turn]
  cases (h.stage j).next x.1 with
  | none => rfl
  | some next =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_and, if_false, Option.elim, started, ← bind_pure_comp]
    split <;> rfl

/-- The oracles of run r. -/
def via' (r : Fin k) : (c : ((Empty ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings) → PU F k (Two (Two (Two (fun _ => Unit) fun _ => Out) Table.Val) Wire.Table.Val c)
  | .inl (.inl (.inl e)) => e.elim | .inl (.inl (.inr z)) => up (onHash z) | .inl (.inr (.weights g)) => up (onKeys (.weights g))
  | .inl (.inr (.mac l a b y)) => route i (.inl (some r, .mac l a b y)) | .inr z => route i (.inr (r, z))
theorem tag_via (r : Fin k) {Q' : Type} {R' : Q' → Type} (g : (c : Q') → F.Code Q A (R' c)) (y : Prog Q' R' α) :
    tag r (y.via g) = y.via fun c => tag r (g c) := via_via ..
theorem left_emb (r : Fin k) (y : Bare F α) (f) : (tag r (emb y)).serve (codeL C C' X i) f = (·, f) <$> y.via (via' i r) := by
  rw [emb, tag_via]
  refine serve_quiet ?_ y f
  rintro (((e | z) | (_ | _)) | z) s
  exacts [e.elim, serve_call .., serve_call .., serve_call .., serve_call ..]
theorem one_emb (y : Bare F α) (f) : up (k := k) (served (emb y) (engineL C C' X) onWire f) = (·, f) <$> y.via (via' i i) := by
  rw [Normal.served_eq, emb, serve_quiet (g' := fun c => match c with
    | .inl (.inl (.inl e)) => e.elim | .inl (.inl (.inr z)) => onHash z | .inl (.inr z) => onKeys z | .inr z => onWire z), up, via_map, via_via]
  · congr 2; funext c
    rcases c with (((e | z) | (_ | _)) | z)
    exacts [e.elim, rfl, (if_pos rfl).symm, rfl, (if_pos rfl).symm]
  · rintro (((e | z) | z) | z) s
    exacts [e.elim, serve_call .., serve_call .., serve_call ..]
variable (key : KeyOnly.Key)
theorem handed_eq (x) (u) : (handed (k := k) x).serve (outer C C' N X ν key) u = up (left C C' N X ν false key x u) := serve_call ..
theorem left_weights (g) (u) : up (k := k) (left C C' N X ν false key (.weights g) u) = (·, u) <$> up (onKeys (.weights g)) := by
  simp only [Over.left, turn, Normal.served_eq, serve_map, look, serve_call, Normal.codeOf, up, via_map, Functor.map_map]
theorem right_emb {r : Fin k} (hr : r ≠ i) (ours) (y : Bare F α) (t u) :
    ((tag r (emb y)).serve (shadow C C' X ours) t).serve (outer C C' N X ν key) u = (fun a => ((a, t), u)) <$> y.via (via' i r) := by
  rw [emb, tag_via, serve_quiet (g' := fun c => match c with
    | .inl (.inl (.inl e)) => e.elim
    | .inl (.inl (.inr z)) => call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inl (.inl z))
    | .inl (.inr (.weights g)) => handed (.weights g)
    | .inl (.inr (.mac l a b y)) => call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inr (.inl (some r, .mac l a b y)))
    | .inr z => call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inr (.inr (r, z)))), serve_map,
    serve_quiet (g' := via' i r), Functor.map_map]
  · rintro (((e | z) | (_ | _)) | z) s
    · exact e.elim
    · exact serve_call ..
    · refine (serve_call ..).trans ?_; simp only [via', route, if_neg hr]; rfl
    · exact (handed_eq ..).trans (left_weights ..)
    · refine (serve_call ..).trans ?_; simp only [via', route, if_neg hr]; rfl
  · rintro (((e | z) | (_ | _)) | z) s
    exacts [e.elim, serve_call .., serve_call .., serve_call .., serve_call ..]
theorem tag_port (r : Fin k) (c : Q) : tag r (port (F := F) (call (R := A) c)) =
    call (R := Two (Two A fun _ => Out) (Tagged.Val (F := F) (k := k))) (.inl (.inl c)) := by
  simp only [tag, port, via_call]
theorem tag_bind (r : Fin k) (x : F.Code Q A α) (f : α → F.Code Q A β) : tag r (x >>= f) = tag r x >>= fun a => tag r (f a) := via_bind ..
theorem tag_map (r : Fin k) (x : F.Code Q A α) (f : α → β) : tag r (f <$> x) = f <$> tag r x := via_map ..
theorem engine_primed (c) (f) : up (k := k) (engineL C C' X c f) = primed (Normal.both C C' X c f) := by rw [Normal.engine_eq]; rfl
/-- Code over H', in the adversary against one run. -/
theorem own_eq (x : F.setting.Code α) (u) :
    (x.via fun z => handed (k := k) (.engine (.hash z))).serve (outer C C' N X ν key) u = (·, u) <$> primed x := by
  rw [serve_quiet (g' := fun z => primed (call z)), primed, up, onPrime, via_via]
  · congr 2
  · intro z s
    rw [handed_eq]
    simp only [Over.left, turn, Normal.served_eq, serve_map, port, runPorts, via_call, serve_call, Normal.codeOf, engineL, adversary, up, via_map, Functor.map_map,
      primed, onPrime]

end LargeTables.Run.Many
