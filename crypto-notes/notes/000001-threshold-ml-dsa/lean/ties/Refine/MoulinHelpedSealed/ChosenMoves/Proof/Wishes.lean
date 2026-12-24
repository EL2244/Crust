import Refine.MoulinHelpedSealed.ChosenMoves.Proof.KeyDefs
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Values
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Still
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Fair
import Refine.MoulinHelpedSealed.Keys.Proof.Wishes
/-! # The values of wishes -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open MoulinHelped.Sealed.OnBytes (others at')
open MoulinHelped.Sessions (pairOf)
open Refine.MoulinHelpedSealed.Keys.Machine (lookup_self mapM_congr)
variable {G : Setup} {α : Type}
variable {β : Type}
namespace Machine
variable (M : Machine G) (b : Wallet G)
/-- A program over the oracles and the KEM, on the wallet b. -/
def low (p : Real G α) : α × Wallet G :=
  let r := Hop.eval M.octet ((p.serve (Purse.use M.X.K M.i) b.toPurse).serve (Making.serve M.pk) b.tops); (r.1.1, ⟨r.1.2, r.2⟩)
theorem low_bind (p : Real G α) (f : α → Real G β) : M.low b (p >>= f) = M.low (M.low b p).2 (f (M.low b p).1) := by
  have e : ((p >>= f).serve (Purse.use M.X.K M.i) b.toPurse).serve (Making.serve M.pk) b.tops = _ :=
    (congrArg (Prog.serve _ · _) (Law.serve_bind ..)).trans (Law.serve_bind ..)
  unfold low; rw [e]; exact congrArg (fun r : (β × Purse G) × Tops => (r.1.1, (⟨r.1.2, r.2⟩ : Wallet G))) (Hop.eval_bind ..)
theorem low_then {p : Real G α} {a b'} (h : M.low b p = (a, b')) (f : α → Real G β) : M.low b (p >>= f) = M.low b' (f a) := by rw [low_bind, h]
theorem low_map {p : Real G α} {a b'} (h : M.low b p = (a, b')) (f : α → β) : M.low b (f <$> p) = (f a, b') := M.low_then b h fun x => pure (f x)
theorem low_pure (a : α) : M.low b (pure a) = (a, b) := rfl
theorem low_oracle (z : Oracle G) : M.low b (.ask (.inl z) .ret) =
    (let r := Hop.eval M.octet (Making.serve M.pk z b.tops); (r.1, ⟨b.toPurse, r.2⟩)) := by
  show (fun r : (_ × Purse G) × Tops => (r.1.1, (⟨r.1.2, r.2⟩ : Wallet G))) (Hop.eval M.octet ((Making.serve M.pk z b.tops) >>= fun r => .ret ((r.1, b.toPurse), r.2))) = _
  rw [Hop.eval_bind]; rfl
theorem low_ora (z : Ora) : M.low b (.ask (.inl (.inl (.inl z))) .ret) = (M.X.ora z, b) := rfl
theorem low_point (x : Spot G) : M.low b (point x) = (M.spot x, b) := (M.low_oracle b (.inl (.inr x))).trans (by
  show (fun r : x.Ans × Tops => (r.1, (⟨b.toPurse, r.2⟩ : Wallet G))) (Hop.eval M.octet ((·, b.tops) <$> value M.pk x)) = _
  rw [Hop.eval_map]; rfl)
def isContext : More G → Bool | .context .. | .cohort .. => true | _ => false
theorem low_more (x : More G) (h : ¬ isContext x = true) : M.low b (Sealed.OnBytes.ChosenMoves.more x) = (M.more b.tops x, b) := (M.low_oracle b (.inr x)).trans (by
  have e : Making.serve M.pk (.inr x) b.tops = (·, b.tops) <$> valueMore M.pk b.tops.read x := by
    cases x <;> first | rfl | exact (h rfl).elim
  rw [e, Hop.eval_map]; rfl)
theorem low_secret (j c) : M.low b (kem (.secret j c)) = (M.secret b j c, b) := rfl
theorem low_key (j h) : M.low b (Sealed.OnBytes.ChosenMoves.keyOf M.i M.spare j h) = (M.keyAt b j h, b) := by
  cases h with
  | none => rfl
  | some h =>
    rw [Sealed.OnBytes.ChosenMoves.keyOf, keyAt]; split_ifs
    · exact (M.low_then b (M.low_more b (.half ..) Bool.false_ne_true) _).trans ((M.low_then b (M.low_secret b _ _) _).trans (M.low_then b (M.low_more b (.half ..) Bool.false_ne_true) _))
    exact (M.low_then b (M.low_secret b _ _) _).trans ((M.low_then b (M.low_more b (.half ..) Bool.false_ne_true) _).trans
      ((M.low_then b (M.low_secret b _ _) _).trans (M.low_then b (M.low_more b (.half ..) Bool.false_ne_true) _)))
/-- The oracles of a call under the names κ. -/
def through (κ : Ring G) : (z : Sealed.OnBytes.Oracle G) → Sealed.OnBytes.Oracle.Ans G z
  | .inl z => M.X.ora z | .inr y => unspot M.i κ y (M.spot (Sealed.OnBytes.ChosenMoves.spot M.i κ y))
theorem low_via (κ : Ring G) (p : Prog (Sealed.OnBytes.Oracle G) (Sealed.OnBytes.Oracle.Ans G) α)
    (r : (z : Sealed.OnBytes.Oracle G) → Real G (Sealed.OnBytes.Oracle.Ans G z)) (h : ∀ z, M.low b (r z) = (M.through κ z, b)) :
    M.low b (p.via r) = (Hop.eval (M.through κ) p, b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact (M.low_then b (h z) _).trans (ih _)
theorem low_mapM {γ : Type} (f : γ → Real G β) (u : γ → β) (h : ∀ a, M.low b (f a) = (u a, b)) (l : List γ) : M.low b (l.mapM f) = (l.map u, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, low_bind, h, ih, low_pure, List.map_cons]
theorem low_old (κ : Ring G) (x) : M.low b (Wish.real M.i M.spare M.hedge (.old κ x)) =
    (Hop.eval (M.through κ) (Want.real M.i (fun j => M.keyAt b j (κ j)) M.hedge x), b) := by
  rw [Wish.real, low_bind, M.low_mapM b _ (fun j => (j, M.keyAt b j (κ j))) fun j => M.low_map b (M.low_key b j _) _]
  dsimp only
  rw [M.low_via b κ _ _ fun z => by rcases z with z | y; exacts [rfl, M.low_map b (M.low_point b _) _],
    Keys.Machine.real_congr M.i (k' := fun j => M.keyAt b j (κ j)) M.hedge x fun j m => by rw [lookup_self _ (by cases x <;> exact m)]; rfl]
theorem low_secretOf (s) : M.low b (Sealed.OnBytes.ChosenMoves.secretOf M.i M.hedge s) = (Move.secretOf M s, b) :=
  (M.low_then b (M.low_point b _) _).trans (M.low_point b _)
theorem low_flow (j h rid out R) : M.low b (Wish.real M.i M.spare M.hedge (.flow j h rid out R)) = (let x := if out then (M.i, j) else (j, M.i); let k := M.keyAt b j h
    update (M.spot (.streams (M.spot (.keyed k (.run rid (rising h R (pairOf M.i j))))) (nums h R x.1 x.2))) .online (M.spot (.keyed k (.pad rid (marks h R x.1 x.2)))), b) :=
  (M.low_then b (M.low_key b j h) _).trans ((M.low_then b (M.low_point b _) _).trans
    ((M.low_then b (M.low_point b _) _).trans (M.low_then b (M.low_point b _) _)))
attribute [local irreducible] Sealed.OnBytes.ChosenMoves.wideOf in
theorem low_wide (s th) : M.low b (Wish.real M.i M.spare M.hedge (.wide s th)) =
    (Sealed.OnBytes.ChosenMoves.wideOf (M.more b.tops (.wide (M.more b.tops (.source (M.spot (.seeds (Move.secretOf M s) th (G.point M.i)) 0))))), b) := by
  rw [Wish.real, M.low_then b (M.low_secretOf b s), M.low_then b (M.low_point b _), M.low_then b (M.low_more b (.source _) Bool.false_ne_true)]
  exact M.low_map b (M.low_more b (.wide _) Bool.false_ne_true) Sealed.OnBytes.ChosenMoves.wideOf
theorem low_send (s t j) : M.low b (Wish.real M.i M.spare M.hedge (.send s t j)) =
    (let m := M.more b.tops (.coins (Move.secretOf M s) t M.i j); let y := encaps M.X.K (b.pk j) m
    if j ∈ G.corrupt then (pad m, b) else (y.1, { b with made := b.made ++ [((j, y.1), y.2)] })) :=
  (M.low_then b (M.low_secretOf b s) _).trans ((M.low_then b (M.low_more b (.coins ..) Bool.false_ne_true) _).trans (by dsimp only; split_ifs <;> rfl))
/-- The hash of a task that bytes name, and the first bytes that the wallet notes. -/
theorem low_context (parts ρ ρ') : M.low b (Wish.real M.i M.spare M.hedge (.context parts ρ ρ')) =
    if (Making.further (G := G) M.pk b.tops.read (.context parts ρ ρ')).isSome then let y := M.X.hashOf "task" parts
      (fun k : Fin 62 => Moulin.Engine.nth y (k + 2), { b with tops := b.tops ++ [(⟨(List.ofFn y).drop 2, 0, ρ, ρ'⟩, (List.ofFn y).take 2)] })
    else (M.more b.tops (.context parts ρ ρ'), b) := by
  refine (M.low_oracle b (.inr (.context parts ρ ρ'))).trans ?_
  rw [Making.serve]
  split_ifs
  · rfl
  · rw [Hop.eval_map]; rfl
theorem low_cohort (y ρ) : M.low b (Wish.real M.i M.spare M.hedge (.cohort y ρ)) =
    if Making.Lists M.pk y ρ then let v := M.X.hashOf "cohort" [y]
      (fun k : Fin 62 => Moulin.Engine.nth v (k + 2), { b with tops := b.tops ++ [(⟨(List.ofFn v).drop 2, 0, ρ, ρ⟩, (List.ofFn v).take 2)] })
    else (M.more b.tops (.cohort y ρ), b) := by
  refine (M.low_oracle b (.inr (.cohort y ρ))).trans ?_
  rw [Making.serve]
  split_ifs
  · rfl
  · rw [Hop.eval_map]; rfl
theorem runs_ask (x : Wish G) (k : x.Ans → Acts G α) : M.runs b (.ask x k) =
    M.runs (M.low b (x.real M.i M.spare M.hedge)).2 (k (M.low b (x.real M.i M.spare M.hedge)).1) := M.low_bind b _ _
theorem runs_wish (x : Wish G) : M.runs b (wish x) = M.low b (x.real M.i M.spare M.hedge) := M.runs_ask b x _
theorem runs_bind (p : Acts G α) (f : α → Acts G β) : M.runs b (p >>= f) = M.runs (M.runs b p).2 (f (M.runs b p).1) := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact ih _ b
  | ask x k ih => exact (M.runs_ask b x _).trans ((ih _ _).trans (by rw [M.runs_ask b x k]))
theorem low_keeps (x : Wish G) (h : noted x = false) : (M.low b (x.real M.i M.spare M.hedge)).2 = b := by
  cases x with
  | old κ x => rw [M.low_old b κ]
  | cts c => exact congrArg Prod.snd (M.low_point b _)
  | send | context | cohort => cases h
  | flow => rw [low_flow]
  | wide => rw [low_wide]
theorem runs_plain (p : Acts G α) (h : Law.Calls noted p 0) (n : NoDraw p) : M.runs b p = (Hop.eval (M.asks b) p, b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact n.elim
  | ask x k ih =>
    have c : noted x = false := by have := h.1; revert this; cases noted x <;> simp
    rw [runs_ask, M.low_keeps b x c, ih _ (by simpa using h.2 _) (n _), Hop.eval_ask, asks, runs_wish]
theorem runs_hush {p : Acts G α} (h : Hush p) : M.runs b p = (Hop.eval (M.asks b) p, b) := M.runs_plain b p h.both.2 h.both.1
theorem low_grows (x : Wish G) : (M.low b (x.real M.i M.spare M.hedge)).2.pk = b.pk ∧ Grows b (M.low b (x.real M.i M.spare M.hedge)).2 := by
  have same : b.pk = b.pk ∧ Grows b b := ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩
  cases x with
  | send => rw [low_send]; dsimp only; split; exacts [same, ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl⟩]
  | cohort => rw [low_cohort]; split; exacts [⟨rfl, rfl, List.prefix_rfl, List.prefix_append ..⟩, same]
  | context => rw [low_context]; split; exacts [⟨rfl, rfl, List.prefix_rfl, List.prefix_append ..⟩, same]
  | _ => rw [M.low_keeps b _ rfl]; exact same
theorem runs_grows (p : Acts G α) : (M.runs b p).2.pk = b.pk ∧ Grows b (M.runs b p).2 := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩
  | draw q k ih => exact ih _ b
  | ask x k ih =>
    rw [runs_ask]
    obtain ⟨a₁, a₂, a₃, a₄⟩ := M.low_grows b x
    obtain ⟨u, v, w, z⟩ := ih (M.low b (x.real M.i M.spare M.hedge)).1 (M.low b (x.real M.i M.spare M.hedge)).2
    exact ⟨u.trans a₁, v.trans a₂, a₃.trans w, a₄.trans z⟩
variable {b} {b' : Wallet G}
theorem lookup_grows {A B : Type} [BEq A] {l l' : List (A × B)} (h : l <+: l') {y} (u : (l.lookup y).isSome) : l'.lookup y = l.lookup y := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 u
  rw [List.lookup_append, hv]; rfl
theorem half_grows {l l' : Tops} (g : l <+: l') {h : Handle G} (o : (l.lookup h.1).isSome) (k a c) :
    M.more l' (.half k a c h) = M.more l (.half k a c h) := by
  obtain ⟨m, x, y⟩ := h
  have e : Making.further M.pk l'.read (.half k a c (m, x, y)) = Making.further M.pk l.read (.half k a c (m, x, y)) := by
    have u : l'.read m = l.read m := congrArg (·.getD []) (lookup_grows g o)
    simp only [Making.further, u]
  simp only [more, valueMore, e]
theorem keyAt_grows (g : Grows b b') {κ : Ring G} (o : M.Owns b κ) (j) : M.keyAt b' j (κ j) = M.keyAt b j (κ j) := by
  rcases e : κ j with _ | x
  · rfl
  · have own : M.secret b' M.i (x.from j M.i) = M.secret b M.i (x.from j M.i) := by rw [secret, secret, if_pos rfl, if_pos rfl, g.1]
    rw [keyAt, keyAt, own]
    split
    · rw [M.half_grows g.2.2 (o j x e).2.2, M.half_grows g.2.2 (o j x e).2.2]
    next n =>
    have : M.secret b' j (x.from M.i j) = M.secret b j (x.from M.i j) := by
      unfold secret; split_ifs with c
      · rw [g.1]
      · rw [lookup_grows g.2.1 ((o j x e).1 c n)]
    have t := (o j x e).2.2; rw [(o j x e).2.1 n] at t
    rw [this, M.half_grows g.2.2 t, M.half_grows g.2.2 t]
theorem owns_grows (g : Grows b b') {κ : Ring G} (o : M.Owns b κ) : M.Owns b' κ := fun j x e =>
  ⟨fun c n => (lookup_grows g.2.1 ((o j x e).1 c n)).symm ▸ (o j x e).1 c n, (o j x e).2.1, (lookup_grows g.2.2 (o j x e).2.2).symm ▸ (o j x e).2.2⟩
theorem knows_grows (g : Grows b b') {y ρ} (o : M.Knows b y ρ) : M.Knows b' y ρ := (lookup_grows g.2.2 (by rw [show b.tops.lookup _ = _ from o]; rfl)).trans o
variable {M} {κ : Ring G} {z nm : Bytes} {l : Shares G}
theorem through_under (hS : M.Ok) (hz : M.Listed z M.home) (n : κ.new = ∅) (y : Point G) (up : M.Usual y) :
    M.through κ (.inr y) = (M.under b z κ nm l).point y := by
  rw [← under_point hS hz y up]
  obtain ⟨of, new⟩ := κ
  subst n
  cases y with
  | keyed k u =>
    cases u with
    | run rid p => exact congrArg (fun n => M.spot (.keyed k (.run rid n))) rising_empty
    | echo a c th e => exact congrArg (fun n => M.spot (.keyed k (.echo n th e))) marks_empty
    | mark lb a c v => exact congrArg (fun n => M.spot (.keyed k (.mark lb n v))) nums_empty
    | pad v p => exact congrArg (fun n => M.spot (.keyed k (.pad v n))) marks_empty
  | _ => rfl
section
variable {Z : Type} {W : Z → Type} {ok : Z → Prop}
/-- The program calls good points alone. -/
def Only (ok : Z → Prop) : Prog Z W α → Prop | .ret _ => True | .draw _ k => ∀ v, Only ok (k v) | .ask z k => ok z ∧ ∀ v, Only ok (k v)
theorem eval_only {g g' : (z : Z) → W z} (h : ∀ z, ok z → g z = g' z) {p : Prog Z W α} (o : Only ok p) : Hop.eval g p = Hop.eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (o _)
  | ask z k ih => rw [Hop.eval_ask, Hop.eval_ask, h z o.1]; exact ih _ (o.2 _)
theorem only_bind {p : Prog Z W α} {f : α → Prog Z W β} (o : Only ok p) (h : ∀ a, Only ok (f a)) : Only ok (p >>= f) := by
  show Only ok (p.bind f)
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun v => ih v (o v)
  | ask z k ih => exact ⟨o.1, fun v => ih v (o.2 v)⟩
theorem only_mapM {f : α → Prog Z W β} (h : ∀ a, Only ok (f a)) (l : List α) : Only ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact only_bind (h a) fun _ => only_bind ih fun _ => trivial
end
theorem asks_old (hS : M.Ok) (hz : M.Listed z M.home) (n : κ.new = ∅) (x : Want G) (f : fair x) : M.asks b (.old κ x) = (M.under b z κ nm l).asks x := by
  rw [asks, runs_wish, low_old]
  let ok : Sealed.OnBytes.Oracle G → Prop := fun z => ∀ y, z = .inr y → M.Usual y
  refine eval_only (ok := ok) (fun z h => ?_) (p := Want.real M.i (fun j => M.keyAt b j (κ j)) M.hedge x) ?_
  · rcases z with z | y
    exacts [rfl, through_under hS hz n y (h y rfl)]
  have a (y : Point G) (h : M.Usual y) : Only ok (at' y) := ⟨fun _ e => Sum.inr.inj e ▸ h, fun _ => trivial⟩
  have pd (v s) : Only ok (Sealed.OnBytes.padOf M.i s fun j => at' (.keyed (M.keyAt b j (κ j)) (.pad v (Sessions.pairOf M.i j)))) :=
    only_bind (only_mapM (fun j => by exact only_bind (a (.keyed (M.keyAt b j (κ j)) (.pad v (Sessions.pairOf M.i j))) trivial) fun _ => trivial) _) fun _ => trivial
  cases x with
  | deposit _ v s => exact pd v s
  | padded v s | verdict v s => exact only_bind (pd v s) fun _ => trivial
  | ora => exact ⟨nofun, fun _ => trivial⟩
  | pub y => exact a y (by cases y <;> trivial)
  | runKey j rid => exact a _ min_le_max
  | hash | tag => exact a _ trivial
  | nonce => exact only_bind (a _ trivial) fun _ => a _ rfl
  | seeds => exact only_bind (a _ trivial) fun _ => only_bind (a _ rfl) fun _ => a _ trivial
  | check | expects => exact only_bind (a _ trivial) fun _ => trivial
  | due v s y => exact only_bind (only_mapM (fun j => a (.keyed (M.keyAt b j (κ j)) (.mark .view j M.i v)) trivial) _) fun _ => trivial
  | close lb v s last m =>
    refine only_bind (only_mapM (fun j => a (.keyed (M.keyAt b j (κ j)) (.mark lb M.i j v)) trivial) _) fun _ =>
      only_bind (only_mapM (fun j => a (.keyed (M.keyAt b j (κ j)) (.mark lb j M.i v)) trivial) _) fun _ => ?_
    dsimp only; split_ifs
    exacts [only_bind (only_mapM (fun x : Party G × Sealed.OnBytes.Mark => a (.markHash v x.1 M.i x.2) trivial) _) fun _ => only_bind (a _ trivial) fun _ => trivial,
      only_bind (p := pure []) trivial fun _ => only_bind (a _ trivial) fun _ => trivial]
/-- The steps of a batch under names have the values of the game without key runs. -/
theorem eval_fair (hS : M.Ok) (hz : M.Listed z M.home) (n : κ.new = ∅) {p : Steps G α} (h : Fair p) : Hop.eval (M.asks b) (old κ p) = (M.under b z κ nm l).runs p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask x k ih => exact (ih _ ⟨h.1.2 _⟩).trans (by rw [asks_old hS hz n x h.1.1]; rfl)
end Machine
theorem wishes : WishPart := fun _ M b => ⟨fun _ p n h => M.runs_plain b p h n, fun _ p => M.runs_grows b p, fun hS _ _ _ _ x hz n f => Machine.asks_old hS hz n x f,
  fun _ _ g o => ⟨M.owns_grows g o, M.keyAt_grows g o, fun z nm l => by unfold Machine.under; rw [funext (M.keyAt_grows g o)]⟩,
  fun armed a y h => (M.runs_hush b ((hush_reads ..).bind fun _ => hush_take _ _ _ h ..)).trans (by rw [Hop.eval_bind]; rfl)⟩
theorem further : FurtherPart := fun _ M b => ⟨fun c => by rw [Machine.asks, M.runs_wish]; exact congrArg Prod.fst (M.low_point b _),
  fun j h rid out R => by rw [Machine.asks, M.runs_wish, M.low_flow], fun s th => by rw [Machine.asks, M.runs_wish, M.low_wide],
  fun s t j => by rw [M.runs_wish, M.low_send], fun κ x => by
    rw [Machine.asks, M.runs_wish, M.low_old]; exact congrArg (Hop.eval · _) (funext fun z => by cases z <;> rfl)⟩
end Refine.MoulinHelpedSealed.ChosenMoves
