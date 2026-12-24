import MoulinMajority.Sealed.Adaptive.Moves.Proof.SealsChest
/-! # Calls that touch no seal, what closes keep true, and closes under names in use -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β A : Type} {W : Gear G}

/-- The parties that have fallen so far. -/
abbrev now (s : Mid G) : Bad := Bad.of s.vault.fallen.toFinset
abbrev gone (s : Mid G) : Finset (Party G) := @Setup.corrupt (now s) G
abbrev Whole (s : Mid G) := @Mid.Out G s (now s)
theorem mem_gone {s : Mid G} {j : Party G} : j ∈ gone s ↔ j ∈ s.vault.fallen := by
  simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, e⟩ => Fin.ext e ▸ List.mem_toFinset.1 hk, fun h => ⟨j, List.mem_toFinset.2 h, rfl⟩⟩
/-- The calls that touch no seal and no tag under one. -/
def flat : Svc G → Bool
  | .ask _ | .wish _ (.old _ (.pub _)) | .wish _ (.old _ (.close ..)) | .wish _ (.old _ (.due ..)) | .wish _ (.old _ (.expects ..)) => false
  | _ => true
theorem not_flat {x : Svc G} (h : ¬ flat x) : (∃ y, x = .ask y) ∨ ∃ i κ, (∃ y, x = .wish i (.old κ (.pub y))) ∨
    (∃ l v S last m, x = .wish i (.old κ (.close l v S last m))) ∨ (∃ v S y, x = .wish i (.old κ (.due v S y))) ∨
    ∃ v j y, x = .wish i (.old κ (.expects v j y)) := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  any_goals exact (h rfl).elim
  · exact .inl ⟨_, rfl⟩
  cases x with
  | old κ x => cases x with
    | pub x => exact .inr ⟨i, κ, .inl ⟨_, rfl⟩⟩
    | close => exact .inr ⟨i, κ, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
    | due => exact .inr ⟨i, κ, .inr (.inr (.inl ⟨_, _, _, rfl⟩))⟩
    | expects => exact .inr ⟨i, κ, .inr (.inr (.inr ⟨_, _, _, rfl⟩))⟩
    | _ => exact (h rfl).elim
  | _ => exact (h rfl).elim
/-- The state t follows s, with the same seals. -/
structure After (s t : Mid G) : Prop where
  grows : Grows s.toChest t.toChest
  tidy : Tidy t.toChest
  formed : t.formed = s.formed
  fresh : t.fresh = s.fresh
  held : t.held = s.held
  clashed : s.clashed → t.clashed
/-- After a call for streams the name is in use, and only a fall changes where keys lead. -/
def Enters (c c' : Chest G) : Svc G → Prop
  | .wish i (.flow j h ..) => (i ∈ c'.vault.fallen ∨ Entered c' i j h) ∧ c'.route = c.route | .fall _ => True | _ => c'.route = c.route
variable {s t : Mid G} {l l' : Label} {v v' : Dig} {S : Finset (Party G)} {i i' j : Party G} {κ : Ring G} {o : Option (Handle G)}
theorem After.gone (a : After s t) (h : j ∈ gone s) : j ∈ gone t := mem_gone.2 (a.grows.fallen (mem_gone.1 h))
theorem After.gave (a : After s t) : t.Gave l v i ↔ s.Gave l v i := by unfold Mid.Gave; rw [a.formed]
theorem After.met (a : After s t) : t.Met l v i j o ↔ s.Met l v i j o := by unfold Mid.Met; rw [a.formed]
theorem After.who (a : After s t) {n} : t.who v n = s.who v n := by unfold Mid.who; rw [a.formed]
theorem under_plain (c : Chest G) (i j o R) {u : Keyed G} (h : ∀ l a b v, u ≠ .mark l a b v) : Only Plain (c.under W look peek true (seen c) i j o R u) :=
  only_mono (under_only ..).1 fun _ w => w.resolve_right fun ⟨_, _, _, _, e, _⟩ => h _ _ _ _ e
theorem plain_streams [Bad] (b : Bool) (s : Mid G) (y n) : Only Plain (s.answer W true b (.streams y n)) := by
  show Only Plain ((s.flows.lookup (y, n)).elim (look (.base (.streams y n))) pure)
  cases s.flows.lookup (y, n)
  exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem obeys_weak {Z : Type} {V : Z → Type} {P P' : Z → Prop} {L L' : α → Prop} {p : Prog Z V α} (h : Obeys P L p) (u : ∀ z, P z → P' z) (w : ∀ a, L a → L' a) :
    Obeys P' L' p := by
  induction p with
  | ret a => exact w a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨u z h.1, fun y => ih y (h.2 y)⟩
theorem obeys_only {Z : Type} {V : Z → Type} {P : Z → Prop} {L : α → Prop} {p : Prog Z V α} (h : Obeys P L p) : Only P p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem flat_obeys' {x : Svc G} (h : flat x) (b : Bool) (s : Mid G) :
    Obeys Plain (fun r => Tidy s.toChest → After s r.2 ∧ Enters s.toChest r.2.toChest x) (mid W true true b x s) := by
  have same {t : Mid G} (k : Tidy s.toChest) (b : t.vault.fallen = s.vault.fallen := by rfl) (c : t.named = s.named := by rfl) (d : t.opened = s.opened := by rfl)
      (e : t.formed = s.formed := by rfl) (f : t.fresh = s.fresh := by rfl) (g : t.held = s.held := by rfl) (u : t.clashed = s.clashed := by rfl) : After s t :=
    ⟨.same b c, k.same b c d, e, f, g, u.trans⟩
  have any {γ} {p : Low G γ} (u : Only Plain p) : Obeys Plain (fun _ => True) p := .any u fun _ => trivial
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  · exact ⟨trivial, fun _ => fun k => ⟨same k, rfl⟩⟩
  · cases h
  · exact .map (.any (one_more _ x).only.1 fun _ => fun k => ⟨same k, rfl⟩)
  · exact ⟨trivial, fun _ => fun k => ⟨same k, rfl⟩⟩
  · exact fun k => ⟨same k, rfl⟩
  · simp only [mid]; split_ifs
    · exact fun k => ⟨same k, trivial⟩
    refine (any (only_mapM fun _ _ => (plain_value _).1)).bind fun _ _ => Obeys.bind (L := fun _ => True) ?_ fun _ _ => .map ?_
    · exact any (only_mapM fun _ _ => ⟨trivial, fun _ => trivial⟩)
    exact obeys_weak (fell_obeys s.toChest j (ref := fun rid a => do pure (← peek (.flow rid j a), ← peek (.flow rid a j))) (wide := fun u th => peek (.wide j u th))
      (fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩) fun _ _ => ⟨trivial, fun _ => trivial⟩) (fun _ => id)
      fun c u k => ⟨⟨(u k).1, (u k).2, rfl, rfl, rfl, fun e => Bool.or_eq_true_iff.2 (.inl e)⟩, trivial⟩
  simp only [mid]; split_ifs with r
  · refine fun k => ⟨same k, ?_⟩
    cases x with
    | flow => exact ⟨.inl (r.resolve_right id), rfl⟩
    | _ => rfl
  cases x with
  | cts | context => exact ⟨trivial, fun _ => fun k => ⟨same k, rfl⟩⟩
  | send u t j =>
    refine .map ?_
    unfold Chest.send
    cases s.sends.lookup (i, u, t, j)
    · exact ⟨trivial, fun _ k => by dsimp only; split_ifs <;> exact ⟨same k, rfl⟩⟩
    · exact fun k => ⟨same k, rfl⟩
  | wide => simp only [Mid.wish]; split_ifs; exacts [fun k => ⟨same k, rfl⟩, ⟨trivial, fun _ => fun k => ⟨same k, rfl⟩⟩]
  | flow j o rid out R =>
    obtain ⟨e, e₁, e₂, -⟩ := enter_spec (W := W) s.toChest i j o
    have fin {t : Mid G} (a : t.vault = (s.toChest.enter W i j o).vault) (b : t.named = (s.toChest.enter W i j o).named) (c : t.opened = (s.toChest.enter W i j o).opened)
        (k : Tidy s.toChest) (d : t.formed = s.formed := by rfl) (f : t.fresh = s.fresh := by rfl) (g : t.held = s.held := by rfl) (u : t.clashed = s.clashed := by rfl) :
        After s t ∧ Enters s.toChest t.toChest (.wish i (.flow j o rid out R)) :=
      let ⟨p, q⟩ := k.enter (W := W) i j o
      ⟨⟨⟨by rw [a]; exact p.fallen, by rw [b]; exact p.named⟩, q.same (by rw [a]) b c, d, f, g, u.trans⟩, .inr fun h m => b ▸ e h m, route_same (a.trans e₁) (c.trans e₂)⟩
    have jd (c : Chest G) : (c.judge i j o rid).2.vault = c.vault ∧ (c.judge i j o rid).2.named = c.named ∧ (c.judge i j o rid).2.opened = c.opened := by
      unfold Chest.judge; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨j₁, j₂, j₃⟩ := jd ((s.toChest.enter W i j o).cast rid R)
    simp only [Mid.wish]
    generalize (if out = true then (i, j) else (j, i)) = x
    split_ifs
    exacts [fun k => fin rfl rfl rfl k, ⟨trivial, fun _ k => fin j₁ j₂ j₃ k⟩, ⟨trivial, fun _ => ⟨trivial, fun _ k => fin j₁ j₂ j₃ k⟩⟩,
      (any (under_plain _ i j o R (u := .run rid (pairOf i j)) nofun)).bind fun _ _ => (any (@plain_streams G W (now s) ..)).bind fun _ _ =>
        (any (plain_padded ..)).bind fun _ _ k => fin rfl rfl rfl k]
  | old κ x => cases x with
    | pub | close | due | expects => cases h
    | seeds => simp only [Mid.wish, Mid.want]; split_ifs; exacts [fun k => ⟨same k, rfl⟩, ⟨trivial, fun _ => fun k => ⟨same k, rfl⟩⟩]
    | runKey =>
      simp only [Mid.wish, Mid.want]; split_ifs
      exacts [fun k => ⟨same k, rfl⟩, .map (.any (under_plain _ _ _ _ _ nofun) fun _ => fun k => ⟨same k, rfl⟩), .map (.any (under_plain _ _ _ _ _ nofun) fun _ => fun k => ⟨same k, rfl⟩)]
    | tag => exact .map (.any (under_plain _ _ _ _ _ nofun) fun _ => fun k => ⟨same k, rfl⟩)
    | check => simp only [Mid.wish, Mid.want]; split_ifs; exacts [.map (.any (under_plain _ _ _ _ _ nofun) fun _ => fun k => ⟨same k, rfl⟩), fun k => ⟨same k, rfl⟩]
    | _ => exact ⟨trivial, fun _ => fun k => ⟨same k, rfl⟩⟩
theorem flat_obeys {x : Svc G} (h : flat x) (b : Bool) (k : Tidy s.toChest) :
    Obeys Plain (fun r => After s r.2 ∧ Enters s.toChest r.2.toChest x) (mid W true true b x s) := obeys_weak (flat_obeys' h b s) (fun _ => id) fun _ u => u k
/-- If no fall has shown a key that was in use in the open, such keys lead where they led. -/
theorem flat_steady {x : Svc G} (h : flat x) (b : Bool) (k : Tidy s.toChest) {T r} (u : Walks T r (mid W true true b x s)) (c : ¬ r.2.clashed) :
    Steady T s.toChest r.2.toChest := by
  have e := (u.obeys (flat_obeys h b k)).2
  have calm (e : r.2.toChest.route = s.toChest.route) : Steady T s.toChest r.2.toChest := fun _ _ _ _ _ => by rw [e]
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 5 exact calm e
  swap
  · cases x with
    | flow => exact calm e.2
    | _ => exact calm e
  simp only [mid] at u; split_ifs at u
  · cases u; exact fun _ _ _ _ _ => rfl
  obtain ⟨known, a, u⟩ := u.bind
  obtain ⟨_, -, u⟩ := u.bind
  obtain ⟨k', -, u⟩ := u.bind
  cases u
  intro z m w y p
  obtain ⟨y', my, q⟩ := a.mapM z (List.mem_filter.2 ⟨m, decide_eq_true w⟩)
  cases p.unique (q.gives (plain_value z).2)
  exact of_not_not fun n => c (Bool.or_eq_true_iff.2 (.inr (List.any_eq_true.2 ⟨y, my, decide_eq_true n⟩)))
abbrev Pads (G : Setup) := List ((Label × Dig × Party G) × Mark × Stream)
/-- They neither read nor change the streams of seals. -/
theorem flat_held {x : Svc G} (h : flat x) (b b' : Bool) (s : Mid G) (u : Pads G) : mid W true true b x { s with held := u } =
    (fun y => (y.1, { y.2 with held := u })) <$> mid W true true b' x s := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  · rfl
  · cases h
  · simp only [mid, Functor.map_map]
  · rfl
  · rfl
  · simp only [mid]; split_ifs
    · rfl
    · simp only [_root_.map_bind, Functor.map_map]
  simp only [mid]; split_ifs
  · rfl
  cases x with
  | cts | context => rfl
  | send => simp only [Mid.wish, Functor.map_map]
  | wide => simp only [Mid.wish, Mid.Crossed]; split_ifs <;> rfl
  | flow =>
    simp only [Mid.wish, apply_ite (Functor.map _)]
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) ?_)
    simp only [_root_.map_bind]; rfl
  | old κ x => cases x with
    | pub | close | due | expects => cases h
    | seeds => simp only [Mid.wish, Mid.want, Mid.Crossed]; split_ifs <;> rfl
    | runKey => simp only [Mid.wish, Mid.want, Mid.Crossed]; split_ifs <;> first | rfl | (rw [Functor.map_map]; rfl)
    | tag => simp only [Mid.wish, Mid.want, Functor.map_map]; rfl
    | check => simp only [Mid.wish, Mid.want]; split_ifs <;> first | rfl | (rw [Functor.map_map]; rfl)
    | _ => rfl
/-- Such a call of a standing party is not refused. -/
theorem mid_want (b : Bool) (s : Mid G) (i : Party G) (κ : Ring G) {x : Want G} (h : flat (.wish i (.old κ x)) = false) :
    mid W true true b (.wish i (.old κ x)) s = if i ∈ gone s then pure ((Wish.old κ x).junk, s) else @Mid.want G W s (now s) true true b i κ x :=
  if_congr ⟨fun u => u.elim mem_gone.2 fun w => (by cases x <;> first | cases w | cases h), fun u => .inl (mem_gone.1 u)⟩ rfl rfl
theorem answer_plain [Bad] (b : Bool) (s : Mid G) {x : Spot G} (h : sealed x = false) : s.answer W true b x = seen s.toChest x :=
  ask_congr _ (by cases x <;> first | rfl | cases h)
theorem answer_real [Bad] (s : Mid G) (x : Spot G) : s.answer W true false x = seen s.toChest x := by
  refine ask_congr _ ?_
  cases x with
  | cover | markHash => simp only [Bool.false_eq_true, false_and, if_false]; split <;> rfl
  | _ => rfl

/-! ## Closes -/
/-- The standing parties among S whose tags for i on v, under the names κ, have not left. -/
def news (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : List (Party G) :=
  (others S i).filter fun j => j ∉ gone s ∧ ¬ s.Met l v j i (κ j)
/-- The state after the first close of party i. -/
def formedBy (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) (held : Pads G) : Mid G :=
  { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := (news s l v S i κ).map (v, ·, i) ++ s.fresh, held := held ++ s.held }
/-- The close agrees with those before it, and its names are in use. -/
def Fine (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Prop :=
  s.Agrees l v S i κ ∧ ∀ j ∈ others S i, Entered s.toChest i j (κ j)
theorem close_eq (b : Bool) (t : Mid G) (last m) : @Mid.close G W t (now t) b i κ l v S last m =
    ((others S i).mapM fun j => tagOf W t.toChest i κ l j true v) >>= fun give => ((others S i).mapM fun j => tagOf W t.toChest i κ l j false v) >>= fun due =>
    (if t.Gave l v i then pure t else formedBy t l v S i κ <$> (if b ∧ news t l v S i κ ≠ [] then
      (fun c => [((l, v, i), total due, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>= fun s =>
    (if last then ((others S i).zip due).mapM fun y => if b ∧ (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else
      look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []) >>= fun hashes =>
    (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), s) := by
  unfold Mid.close
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  simp only [ne_eq, List.map_eq_nil_iff]
  by_cases a : t.Gave l v i <;> by_cases c : b ∧ ¬ news t l v S i κ = [] <;> cases last <;> simp only [a, news] at c ⊢ <;>
    simp only [c, if_true, if_false, not_false_eq_true, Bool.false_eq_true, bind_map_left, map_pure, pure_bind, formedBy, news, and_self] <;> rfl
/-- What closes and other calls keep true. -/
structure Kept (s : Mid G) : Prop where
  tidy : Tidy s.toChest
  fine : ∀ y ∈ s.formed, Fine s y.1.1 y.1.2.1 y.2.1 y.1.2.2 y.2.2
  fresh : ∀ v j i, (v, j, i) ∈ s.fresh → ∃ l S, s.formed.lookup (l, v, i) = some S ∧ j ∈ others S.1 i ∧ (s.held.lookup (l, v, i)).isSome
  old : ∀ l v i S, s.formed.lookup (l, v, i) = some S → ∀ j ∈ others S.1 i, j ∉ gone s → s.Met l v j i (S.2 j) ∨ (v, j, i) ∈ s.fresh
  held : ∀ l v i, (s.held.lookup (l, v, i)).isSome → s.Gave l v i
/-- The state at the start. -/
abbrev start (K : Keys G) (x : Party G → Dig) : Mid G := { vault := { keys := K }, ring := { seeds := x } }
theorem kept_start (K : Keys G) (x) : Kept (start K x) := ⟨⟨nofun, nofun⟩, nofun, nofun, nofun, nofun⟩
theorem Kept.after (k : Kept s) (a : After s t) : Kept t := by
  refine ⟨a.tidy, fun y m => ?_, fun v j i m => ?_, fun l v i S e j m u => ?_, fun l v i h => a.gave.2 (k.held _ _ _ (a.held ▸ h))⟩
  · rw [a.formed] at m
    exact ⟨by unfold Mid.Agrees; rw [a.formed]; exact (k.fine y m).1, fun j u => ((k.fine y m).2 j u).grows a.grows⟩
  · rw [a.formed, a.held]; exact k.fresh _ _ _ (a.fresh ▸ m)
  · rw [a.met, a.fresh]; exact k.old _ _ _ _ (a.formed ▸ e) j m fun w => u (a.gone w)
theorem mem_news : j ∈ news s l v S i κ ↔ j ∈ others S i ∧ j ∉ gone s ∧ ¬ s.Met l v j i (κ j) := by simp [news]
theorem mem_others : j ∈ others S i ↔ j ∈ S.erase i := Finset.mem_sort _
section
variable {held : Pads G}
theorem formedBy_lookup : (formedBy s l v S i κ held).formed.lookup (l', v', i') =
    if (l', v', i') = (l, v, i) then some (S, κ) else s.formed.lookup (l', v', i') := by
  simp only [formedBy, List.lookup_cons]; split_ifs with c
  · rw [c, BEq.rfl]
  · rw [beq_false_of_ne c]
theorem gave_formedBy : (formedBy s l v S i κ held).Gave l' v' i' ↔ (l', v', i') = (l, v, i) ∨ s.Gave l' v' i' := by
  unfold Mid.Gave; rw [formedBy_lookup]; split_ifs with c <;> simp [c]
theorem gave_of {y} (e : s.formed.lookup (l, v, i) = some y) : s.Gave l v i := by unfold Mid.Gave; rw [e]; rfl
theorem met_of (e : s.formed.lookup (l, v, i) = some (S, κ)) (j : Party G) : s.Met l v i j (κ j) := ⟨_, e, rfl⟩
theorem met_up (g : ¬ s.Gave l v i) (m : s.Met l' v' i' j o) : (formedBy s l v S i κ held).Met l' v' i' j o := by
  obtain ⟨x, e, u⟩ := m
  exact ⟨x, by rw [Option.mem_def, formedBy_lookup, if_neg fun c => g (by cases c; exact gave_of e)]; exact e, u⟩
theorem formed_new : (formedBy s l v S i κ held).formed.lookup (l, v, i) = some (S, κ) := by rw [formedBy_lookup, if_pos rfl]
/-- All who gave on a hash did so under one label and among one set. -/
theorem Kept.same (k : Kept s) {y y'} (h : s.formed.lookup (l, v, i) = some y) (h' : s.formed.lookup (l', v, i') = some y') :
    l' = l ∧ y'.1 = y.1 ∧ (i' = i → y'.2 = y.2) :=
  let ⟨a, b, c, _⟩ := (k.fine _ (lookup_mem h)).1.1 _ (lookup_mem h') rfl; ⟨a, b, c⟩
theorem Kept.role (k : Kept s) {y y'} (h : s.formed.lookup (l, v, i) = some y) (h' : s.formed.lookup (l', v, i') = some y') : y'.2.new = y.2.new :=
  ((k.fine _ (lookup_mem h)).1.1 _ (lookup_mem h') rfl).2.2.2
theorem Kept.inside (k : Kept s) {y} (h : s.formed.lookup (l, v, i) = some y) : i ∈ y.1 := (k.fine _ (lookup_mem h)).1.2.1
theorem Kept.apart (k : Kept s) {y} (h : s.formed.lookup (l, v, i) = some y) : Set.InjOn (number y.2.new) y.1 := (k.fine _ (lookup_mem h)).1.2.2
/-- A number names its party among those that seal on the hash. -/
theorem Kept.who_of (k : Kept s) {y} (h : s.formed.lookup (l, v, i) = some y) (m : j ∈ y.1) : s.who v (number y.2.new j) = some j := by
  unfold Mid.who
  cases e : s.formed.find? (·.1.2.1 = v) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e _ (lookup_mem h))
  | some z =>
    obtain ⟨-, a, -, b⟩ := (k.fine _ (lookup_mem h)).1.1 z (List.mem_of_find?_eq_some e) (by have := List.find?_some e; exact of_decide_eq_true this)
    show (z.2.1.filter (number z.2.2.new · = _)).min = some j
    rw [a, b, show y.1.filter (number y.2.new · = number y.2.new j) = {j} from Finset.ext fun x => ⟨fun u =>
      Finset.mem_singleton.2 (k.apart h (Finset.mem_filter.1 u).1 m (Finset.mem_filter.1 u).2), fun u => Finset.mem_filter.2 ⟨Finset.mem_singleton.1 u ▸ m, by rw [Finset.mem_singleton.1 u]⟩⟩]
    rfl
theorem Kept.of_who (k : Kept s) {y n} (h : s.formed.lookup (l, v, i) = some y) (w : s.who v n = some j) : number y.2.new j = n := by
  unfold Mid.who at w
  obtain ⟨z, e, u⟩ := Option.bind_eq_some_iff.1 w
  obtain ⟨-, -, -, b⟩ := (k.fine _ (lookup_mem h)).1.1 z (List.mem_of_find?_eq_some e) (by have := List.find?_some e; exact of_decide_eq_true this)
  rw [← b]; exact (Finset.mem_filter.1 (Finset.mem_of_min u)).2
theorem own_set (ag : Fine s l v S i κ) (g : s.Gave l v i) : s.formed.lookup (l, v, i) = some (S, κ) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨-, a, b, -⟩ := ag.1.1 _ (lookup_mem e) rfl
  exact e.trans (congrArg some (Prod.ext a (b rfl)))
theorem Kept.formed (k : Kept s) (ag : Fine s l v S i κ) (new : ¬ s.Gave l v i)
    (hh : if news s l v S i κ = [] then held = [] else ∃ z, held = [((l, v, i), z)]) : Kept (formedBy s l v S i κ held) := by
  have up {a} (h : (s.held.lookup a).isSome) : ((held ++ s.held).lookup a).isSome := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h; exact lookup_of_mem (List.mem_append_right _ (lookup_mem e))
  refine ⟨k.tidy, fun y m => ⟨⟨fun z m' e => ?_, (List.mem_cons.1 m).elim (fun e => e ▸ ag.1.2) fun m => (k.fine y m).1.2⟩,
    (List.mem_cons.1 m).elim (fun e => e ▸ ag.2) fun m => (k.fine y m).2⟩, fun w j a m => ?_,
    fun l' v' i' S' e j m u => ?_, fun l' v' i' h => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    · exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
    · exact ag.1.1 z m' e
    · have := ag.1.1 y m e.symm
      exact ⟨this.1.symm, this.2.1.symm, fun c => (this.2.2.1 c.symm).symm, this.2.2.2.symm⟩
    · exact (k.fine y m).1.1 z m' e
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨j', mj, e⟩ := List.mem_map.1 m
      cases e
      rw [if_neg (List.ne_nil_of_mem mj)] at hh
      obtain ⟨z, rfl⟩ := hh
      exact ⟨l, _, formed_new, (mem_news.1 mj).1, lookup_of_mem (.head _)⟩
    · obtain ⟨l', S', e, mj, h⟩ := k.fresh w j a m
      refine ⟨l', S', ?_, mj, up h⟩
      rw [formedBy_lookup, if_neg fun c => new (by cases c; exact gave_of e), e]
  · rw [formedBy_lookup] at e
    split_ifs at e with c
    · cases c; cases e
      by_cases g : s.Met l v j i (κ j)
      exacts [.inl (met_up new g), .inr (List.mem_append_left _ (List.mem_map.2 ⟨j, mem_news.2 ⟨m, u, g⟩, rfl⟩))]
    · exact (k.old _ _ _ _ e j m u).imp (met_up new) (List.mem_append_right _)
  · obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h
    rcases List.mem_append.1 (lookup_mem e) with m | m
    · split_ifs at hh
      · subst hh; cases m
      · obtain ⟨z, rfl⟩ := hh; cases List.mem_singleton.1 m; exact gave_formedBy.2 (.inl rfl)
    · exact gave_formedBy.2 (.inr (k.held _ _ _ (lookup_of_mem m)))
end

/-! ## The host that refuses a close under a name that is not in use -/
def wary (W : Gear G) (b : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .wish i (.old κ (.close l v S last m)), s => if i ∈ gone s ∨ ¬ Fine s l v S i κ then pure (([], [], []), s) else @Mid.close G W s (now s) b i κ l v S last m
  | x, s => mid W true true b x s
def isClose : Svc G → Bool := (· matches .wish _ (.old _ (.close ..)))
theorem wary_other {x : Svc G} (h : isClose x = false) (b : Bool) (s : Mid G) : wary W b x s = mid W true true b x s := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 6 rfl
  cases x with
  | old κ x => cases x <;> first | rfl | cases h
  | _ => rfl
theorem flat_other {x : Svc G} (h : flat x) : isClose x = false := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 6 rfl
  cases x with
  | old κ x => cases x <;> first | rfl | cases h
  | _ => rfl
/-- The verdict. -/
def won (b : Bool) (s : Mid G) : Bool := b && decide ((if true then s.Apart else s.Sound) ∧ (true → s.Clean))
def begin (G : Setup) : Low G (Mid G) := .draw (unif (Keys G)) fun K => .draw (unif (Party G → Dig)) fun x => .ret (start K x)
/-- The game with the host h. -/
def hosted (h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (belowLaw G) (((), ·) <$> begin G) h fun b s => pure (won b s)
theorem hosted_eq (h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (B : Caller (Svc.Ans (G := G))) : (hosted h).chance B =
    (lazy (belowLaw G) (.draw (unif (Keys G)) fun K => (Prog.draw (unif (Party G → Dig)) fun x => (B ()).serve h (start K x)) >>= fun r => pure (won r.1 r.2))
      (fun _ => none) true).toReal := by
  rw [hosted, chance_on]; rfl
theorem Sim.self {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {L : α → Prop} {p : Prog Z V α} (h : Obeys P L p) :
    ∀ T, Sim ν ν p T p T fun a T a' T' => a = a' ∧ T = T' ∧ L a := by
  induction p with
  | ret a => exact fun T => .pure ⟨rfl, rfl, h⟩
  | draw q k ih => exact fun T => .draw q fun b _ => ih b (h b) T
  | ask z k ih => exact fun T => Sim.ask (fun y => y) (PMF.map_id _) Option.map_id' fun y => ih y (h.2 y) _
theorem only_true {Z : Type} {V : Z → Type} (p : Prog Z V α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨trivial, ih⟩
theorem mid_grows (b : Bool) (x : Svc G) (k : Tidy s.toChest) :
    Obeys (fun _ => True) (fun r => Grows s.toChest r.2.toChest ∧ Tidy r.2.toChest ∧ Enters s.toChest r.2.toChest x ∧ (s.clashed → r.2.clashed)) (mid W true true b x s) := by
  by_cases f : flat x
  · exact obeys_weak (flat_obeys f b k) (fun _ _ => trivial) fun _ u => ⟨u.1.grows, u.1.tidy, u.2, u.1.clashed⟩
  have me : Grows s.toChest s.toChest ∧ Tidy s.toChest ∧ s.toChest.route = s.toChest.route ∧ (s.clashed → s.clashed) := ⟨.same rfl rfl, k, rfl, id⟩
  have any {γ} (p : Low G γ) : Obeys (fun _ => True) (fun _ => True) p := .any (only_true p) fun _ => trivial
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact .map (.any (only_true _) fun _ => me)
  all_goals rw [mid_want _ _ _ _ rfl]; simp only [Mid.want]; split_ifs
  any_goals first | exact me | exact .map (.any (only_true _) fun _ => me)
  rw [close_eq]
  refine (any _).bind fun _ _ => (any _).bind fun _ _ => Obeys.bind (L := fun t => t.toChest = s.toChest ∧ t.clashed = s.clashed) ?_ fun t ⟨e, e'⟩ =>
    (any _).bind fun _ _ => (any _).bind fun _ _ => by show Grows _ t.toChest ∧ Tidy t.toChest ∧ t.toChest.route = _ ∧ (_ → t.clashed = true); rw [e, e']; exact me
  split_ifs
  exacts [⟨rfl, rfl⟩, .map (.any (only_true _) fun _ => ⟨rfl, rfl⟩), ⟨rfl, rfl⟩]
/-- The names in n are in use, or their holder has fallen. -/
def Using (s : Mid G) (n : List (Party G × Party G × Handle G)) : Prop := ∀ i j h, (i, j, h) ∈ n → i ∈ s.vault.fallen ∨ Entered s.toChest i j (some h)
theorem wary_serve (b : Bool) (h h' : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (hh : h = mid W true true b ∧ h' = wary W b ∨ h = wary W b ∧ h' = mid W true true b)
    (p : Served G Bool) : ∀ q n s T, Owned p q n → Tidy s.toChest → Using s n →
    Sim (belowLaw G) (belowLaw G) (p.serve h s) T (p.serve h' s) T fun a _ a' _ => a = a' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => .pure rfl
  | draw d k ih => exact fun q n s T w t u => .draw d fun c m => ih c q n s T (w c m) t u
  | ask x k ih =>
    intro q n s T w t u
    have e : wary W b x s = mid W true true b x s := by
      by_cases c : isClose x
      swap; · exact wary_other (eq_false_of_ne_true c) ..
      rcases not_flat (fun f => by rw [flat_other f] at c; cases c) with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
      any_goals cases c
      rw [mid_want _ _ _ _ rfl]; simp only [wary, Mid.want, true_and]
      by_cases hi : i ∈ gone s
      · rw [if_pos (.inl hi), if_pos hi]; rfl
      rw [if_neg hi]
      exact if_congr ⟨fun a c => a.elim hi fun a => a ⟨c, fun j m h e => (u i j h (w.1 j m h e)).resolve_left (fun y => hi (mem_gone.2 y)) h rfl⟩,
        fun a => .inr fun c => a c.1⟩ rfl rfl
    have e' : h x s = mid W true true b x s ∧ h' x s = mid W true true b x s := by
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨rfl, e⟩, ⟨e, rfl⟩]
    show Sim _ _ (h x s >>= _) T (h' x s >>= _) T _
    rw [e'.1, e'.2]
    refine (Sim.self (mid_grows b x t) T).bind ?_
    rintro r T _ _ ⟨rfl, rfl, g, t', en, -⟩
    have u' : Using r.2 n := fun i j h m => (u i j h m).imp (g.fallen ·) (·.grows g)
    rcases x with z | x | x | z | j | j | ⟨i, x⟩
    iterate 6 exact ih _ q n _ T (w _) t' u'
    cases x with
    | old => exact ih _ q n _ T (w.2 _) t' u'
    | send => exact ih _ _ n _ T (w.2 _) t' u'
    | flow j o =>
      refine ih _ q _ _ T (w.2 _) t' fun i' j' h m => (List.mem_append.1 m).elim (fun m => ?_) (u' _ _ _)
      obtain ⟨h', m, e⟩ := List.mem_map.1 m
      cases e; cases Option.mem_toList.1 m; exact en.1
    | _ => exact ih _ q n _ T (w _) t' u'
theorem wary_le (b : Bool) {B : Caller (Svc.Ans (G := G))} (w : Owns B) :
    (staged W true true b true true).chance B ≤ (hosted (wary W b)).chance B ∧ (hosted (wary W b)).chance B ≤ (staged W true true b true true).chance B := by
  rw [show staged W true true b true true = hosted (mid W true true b) from rfl, hosted_eq, hosted_eq]
  exact ⟨lazy_of_sim _ fun K => .draw _ fun x _ => (wary_serve b _ _ (.inl ⟨rfl, rfl⟩) _ _ _ _ _ w (kept_start K x).tidy nofun).mono fun _ _ _ _ e => by rw [e],
    lazy_of_sim _ fun K => .draw _ fun x _ => (wary_serve b _ _ (.inr ⟨rfl, rfl⟩) _ _ _ _ _ w (kept_start K x).tidy nofun).mono fun _ _ _ _ e => by rw [e]⟩

/-! ## Runs that are lost -/
def junk : (x : Svc G) → x.Ans
  | .ora z | .side z => (Ora.law z).support_nonempty.some | .ask x => x.law.support_nonempty.some | .more x => x.law.support_nonempty.some
  | .pk _ => [] | .fall _ => ((0, 0), ⟨0, fun _ => [], []⟩) | .wish _ x => x.junk
section
variable {σ Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (D : σ → Prop) {h h' : (x : Svc G) → σ → Prog Z V (x.Ans × σ)}
/-- The host stops once its state meets D. -/
def frozen (h : (x : Svc G) → σ → Prog Z V (x.Ans × σ)) (x : Svc G) (s : σ) : Prog Z V (x.Ans × σ) := if D s then pure (junk x, s) else h x s
/-- If D lasts under h and loses, what a host does at such states does not count. -/
theorem lost_le (I : σ → Prop) (keep : ∀ x s, I s → Obeys (fun _ => True) (fun r => I r.2 ∧ (D s → D r.2)) (h x s)) (same : ∀ x s, ¬ D s → h x s = h' x s)
    {l : Bool × σ → Bool} (lost : ∀ r, D r.2 → l r = false) (p : Served G Bool) : ∀ s T, I s →
    lazy ν (p.serve h s >>= fun r => pure (l r)) T true ≤ lazy ν (p.serve h' s >>= fun r => pure (l r)) T true := by
  have dead (p : Served G Bool) : ∀ s, I s → D s → Obeys (fun _ => True) (fun r => D r.2) (p.serve h s) := by
    induction p with
    | ret a => exact fun _ _ d => d
    | draw q k ih => exact fun s i d b => ih b s i d
    | ask x k ih => exact fun s i d => (keep x s i).bind fun r u => ih _ _ u.1 (u.2 d)
  induction p with
  | ret a => exact fun _ _ _ => le_rfl
  | draw q k ih => exact fun s T i => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b _ => ih b s T i).trans_eq (lazy_drawn q _ T).symm)
  | ask x k ih =>
    intro s T i
    by_cases d : D s
    · exact ((dead _ s i d).le (c := 0) (fun a T u _ => by simp [lost a u, lazy_pure]) T fun _ _ => trivial).trans zero_le
    show lazy ν ((h x s >>= _) >>= _) T true ≤ lazy ν ((h' x s >>= _) >>= _) T true
    rw [then_assoc, then_assoc, ← same x s d]
    refine Sim.self (keep x s i) T _ _ ?_
    rintro r T _ _ ⟨rfl, rfl, u, -⟩
    exact ih _ _ T u
theorem frozen_keeps (x : Svc G) (s : σ) : Obeys (fun _ => True) (fun r => True ∧ (D s → D r.2)) (frozen D h x s) := by
  unfold frozen; split_ifs with d
  exacts [⟨trivial, id⟩, .any (only_true _) fun _ => ⟨trivial, fun u => (d u).elim⟩]
end
theorem won_lost {b : Bool} (h : s.clashed) : won b s = false := by simp [won, Mid.Apart, Mid.Sound, h]
/-- The host h, until a fall shows a key that was in use in the open. -/
abbrev halted (h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) := frozen (fun s : Mid G => s.clashed = true) h
theorem halted_le (h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)) (B : Caller (Svc.Ans (G := G))) : (hosted (halted h)).chance B ≤ (hosted h).chance B := by
  rw [hosted_eq, hosted_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [lazy_drawn, lazy_drawn]
  refine avg_le_avg fun K _ => (lazy_drawn _ _ _).trans_le ((avg_le_avg fun x _ => ?_).trans_eq (lazy_drawn _ _ _).symm)
  exact lost_le _ (fun _ => True) (fun x s _ => frozen_keeps _ x s) (fun _ _ d => if_neg d) (fun _ => won_lost) _ _ _ trivial
theorem le_halted {h : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)} (keep : ∀ x (s : Mid G), Tidy s.toChest →
    Obeys (fun _ => True) (fun r => Tidy r.2.toChest ∧ (s.clashed → r.2.clashed)) (h x s)) (B : Caller (Svc.Ans (G := G))) :
    (hosted h).chance B ≤ (hosted (halted h)).chance B := by
  rw [hosted_eq, hosted_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [lazy_drawn, lazy_drawn]
  refine avg_le_avg fun K _ => (lazy_drawn _ _ _).trans_le ((avg_le_avg fun x _ => ?_).trans_eq (lazy_drawn _ _ _).symm)
  exact lost_le _ (fun s => Tidy s.toChest) keep (fun _ _ d => (if_neg d).symm) (fun _ => won_lost) _ _ _ (kept_start K x).tidy
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
