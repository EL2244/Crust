import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesBase
/-! # A tag between standing parties passes only if it was made -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Sealed (via_mapM both_only Only.mapM')
open MoulinMajority.Adaptive.Sealed.Thin (ask_both mem_fallen opened_pair)
open MoulinMajority.Linking.Name (rest)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

namespace Tags
/-! ## The service with private tables, as code -/
theorem via_atom {Z : Type} {V : Z → Type} (r : (a : Atom G) → Prog Z V a.Ans) (a : Atom G) : (atom a).via r = r a := bind_pure (r a)
theorem answering_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (r : (a : Q) → Prog Z V (R a)) (i : Party G) (ora pub rd key) (x : Want G) :
    (answering (m := Prog Q R) i ora pub rd key x).via r =
      answering i (fun z => (ora z).via r) (fun x => (pub x).via r) (fun c => (rd c).via r) (fun j u => (key j u).via r) x := by
  cases x with
  | check | expects => exact Hop.via_map ..
  | due => exact (Hop.via_map ..).trans (congrArg _ (via_mapM ..))
  | close l v S last m => cases last <;> simp only [answering, Hop.via_bind, via_mapM, if_true, Bool.false_eq_true, if_false] <;> rfl
  | _ => rfl
theorem map_of {f : α → β} {p q : Low G α} (e : p = q) : f <$> p = f <$> q := e ▸ rfl
variable (W : Gear G) (u : Mid G) (s : Chest G) (a : Shown G)
/-- The state with the chest s, the shown keys a, and the notes of u. -/
def merge : Mid G := { u with vault := s.vault, ring := s.ring, sends := s.sends, kept := s.kept, named := s.named, opened := a }
/-- No stream was set. -/
structure Flat : Prop where (truth : u.truth = []) (offs : u.offs = []) (flows : u.flows = []) (wides : u.wides = []) (held : u.held = [])
theorem enter_merge (i j o) : (merge u s a).toChest.enter W i j o = (merge u (s.enter W i j o) a).toChest := by
  cases o with
  | none => rfl
  | some h =>
    by_cases c : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h)
    · rw [s.enter_known W c]; exact Chest.enter_known W _ c
    · rw [Chest.enter, Chest.enter, if_neg c, if_neg (by exact c)]; rfl
theorem found_merge (i j o) : (merge u s a).toChest.found W i j o = s.found W i j o := by rw [Chest.found, enter_merge]; rfl
theorem found_some {s : Chest G} {i j o z} (e : s.found W i j o = some z) : o = some z.h ∧ z.i = i ∧ z.j = j ∧ z ∈ (s.enter W i j o).named := by
  obtain ⟨h, rfl, e⟩ := Option.bind_eq_some_iff.1 e
  have w := List.find?_some e
  cases of_decide_eq_true w; exact ⟨rfl, rfl, rfl, List.mem_of_find?_eq_some e⟩
theorem own_eq (k : Chest G) {hid : Bool} (o) {y : Keyed G} (h : hid = false ∨ ∀ rid p, y ≠ .run rid p) : k.own look peek hid o y = owned peek o y := by
  cases y with
  | run rid p => rw [Chest.own, if_neg fun c => h.elim (fun e => by simp [e] at c) fun e => e rid p rfl]; rfl
  | _ => rfl
theorem owned_via (b o) (y : Keyed G) : (owned extra o y).via ((plain b).run s a) = owned peek o y := by cases y <;> rfl
variable {u}
theorem ask_eq (f : Flat u) {hid : Bool} (x : Point G) (h : hid = false ∨ ∃ y k, x = .keyed y k ∧ ∀ rid p, k ≠ .run rid p) :
    (merge u s a).toChest.ask look peek hid (fun x => look (.base x)) x = (pub s.vault x).via ((plain true).run s a) := by
  refine ask_both (m := Low G) (m' := Atoms G) s.vault (fun _ p q => p = q.via ((plain true).run s a)) x (fun c m => ?_) ?_
  · cases m with
    | key => exact own_eq _ none (h.imp id fun ⟨_, _, e, n⟩ => by cases e; exact n)
    | _ => rfl
  · cases x with
    | keyed y k =>
      refine Eq.trans ?_ (via_atom _ (.keyed y k)).symm
      exact congrArg (Option.elim _ _) (funext fun z => own_eq _ _ (h.imp id fun ⟨_, _, e, n⟩ => by cases e; exact n))
    | streams y i j => exact congrArg (fun l => (List.lookup (y, i, j) l).elim _ pure) f.flows
    | _ => rfl
theorem using_eq (f : Flat u) {hid : Bool} (i j o) {y : Keyed G} (h : hid = false ∨ ∀ rid p, y ≠ .run rid p) :
    (merge u s a).using W hid i j o y = (key W s i j o y).via ((plain true).run s a) := by
  rw [Mid.using, Chest.under_eq, found_merge, key, own_eq _ o h]
  cases e : s.found W i j o with
  | none => exact (owned_via ..).symm
  | some z =>
    dsimp only [Option.elim]
    split
    · rw [via_atom, (found_some W e).1]; rfl
    · rw [Hop.via_bind, via_atom]
      exact congrArg _ (funext fun k => ask_eq s a f _ (h.imp id fun n => ⟨k, y, rfl, n⟩))
theorem more_eq (f : Flat u) (x : More G) : (merge u s a).toChest.more peek x = (more s.vault x).via ((plain true).run s a) := by
  cases x with
  | cts => rfl
  | half k y => exact (via_atom ((plain true).run s a) (.half k y)).symm
  | wide y => exact congrArg (fun l => (List.lookup y l).elim _ pure) f.wides
  | coins y t i j =>
    show Option.elim (s.vault.draws.find? _) _ _ = Prog.via _ (Option.elim (s.vault.draws.find? _) _ _)
    cases s.vault.draws.find? _
    · rfl
    · dsimp only [Option.elim]; split <;> rfl
theorem fell_via (b) (k : Vault G) (j) : (k.fell cell j).via ((plain b).run s a) = k.fell look j := by
  simp only [Vault.fell, Hop.via_bind, via_mapM]; rfl
section
variable [Bad]
theorem answer_eq (f : Flat u) (x : Point G) : (merge u s a).answer W false false x = (pub s.vault x).via ((plain true).run s a) := by
  refine Eq.trans (congrFun (congrArg _ (funext fun x => ?_)) x) (ask_eq s a f x (.inl rfl))
  cases x with
  | cover l y v i => dsimp only; split <;> simp
  | markHash v j i y => dsimp only; split <;> simp
  | _ => rfl
/-- The notes after a first close without ideal seals. -/
def closedBy (t : Mid G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) : Mid G := if t.Gave l v i then t else
  { t with formed := ((l, v, i), S, κ) :: t.formed
           fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ t.Met l v j i (κ j)).map (v, ·, i) ++ t.fresh }
end
abbrev Made (G : Setup) := Option (Handle G) × Party G × Party G × Dig × Vals
/-- The tags that a call makes. -/
def madeBy (F : List (Party G)) : Svc G → List (Made G) | .wish i (.old κ (.tag j v e)) => if i ∈ F then [] else [(κ j, i, j, v, e)] | _ => []
/-- The call tests a tag between standing parties that was not made. -/
def Blind (F : List (Party G)) (made : List (Made G)) (x : Svc G) : Prop :=
  ∃ i κ j v e y, x = .wish i (.old κ (.check j v e y)) ∧ i ∉ F ∧ j ∉ F ∧ (κ j, j, i, v, e) ∉ made
theorem want_eq [Bad] (f : Flat u) (i κ) (x : Want G) (hi : i ∉ s.vault.fallen) (b : ∀ j, j ∈ G.corrupt ↔ j ∈ s.vault.fallen)
    (n : ¬ Blind s.vault.fallen u.made (.wish i (.old κ x))) : ∃ F : x.Ans → Mid G,
    (∀ r, Flat (F r) ∧ (F r).made = madeBy s.vault.fallen (.wish i (.old κ x)) ++ u.made) ∧ (merge u s a).want W false false false i κ x =
      (fun y => (y, merge (F y) { s with vault := s.vault.noted i x } a)) <$>
        (answering i (fun z => atom (.ora z)) (pub s.vault) cell (fun j => key W s i j (κ j)) x).via ((plain true).run s a) := by
  have mk (l j v) : (merge u s a).mark W i κ l j true v = (key W s i j (κ j) (.mark l i j v)).via ((plain true).run s a) := using_eq W s a f i j _ (.inr nofun)
  have mk' (l j v) : (merge u s a).mark W i κ l j false v = (key W s i j (κ j) (.mark l j i v)).via ((plain true).run s a) := using_eq W s a f i j _ (.inr nofun)
  rw [answering_via]
  cases x with
  | ora z => exact ⟨fun _ => u, fun _ => ⟨f, rfl⟩, rfl⟩
  | hash x => exact ⟨fun y => { u with seen := (.inl x, y) :: u.seen }, fun _ => ⟨{ f with }, rfl⟩, rfl⟩
  | pub x => exact ⟨fun _ => u, fun _ => ⟨f, rfl⟩, by rw [Mid.want]; exact map_of (answer_eq W s a f x)⟩
  | nonce w => exact ⟨fun y => { u with seen := (.inr (.inl (i, w)), y) :: u.seen }, fun _ => ⟨{ f with }, rfl⟩, rfl⟩
  | seeds w th => exact ⟨fun _ => u.note th false, fun _ => ⟨{ f with }, rfl⟩, by rw [Mid.want, if_neg (by simp)]; rfl⟩
  | runKey j rid =>
    by_cases c : j ∈ G.corrupt
    · refine ⟨fun y => { u.note rid false with rks := (rid, y) :: u.rks }, fun _ => ⟨{ f with }, rfl⟩, ?_⟩
      rw [Mid.want, if_neg (by simp)]; dsimp only; rw [if_pos c]
      exact congrArg _ (using_eq W s a (u := u.note rid false) { f with } i j _ (.inl rfl))
    · refine ⟨fun y => { u.note rid false with names := u.names ++ [((rid, pairOf i j), κ j)], rks := (rid, y) :: u.rks }, fun _ => ⟨{ f with }, rfl⟩, ?_⟩
      rw [Mid.want, if_neg (by simp)]; dsimp only; rw [if_neg c]
      exact congrArg _ (using_eq W s a (u := { u.note rid false with names := u.names ++ [((rid, pairOf i j), κ j)] }) { f with } i j _ (.inl rfl))
  | tag j v e =>
    exact ⟨fun _ => { u with made := (κ j, i, j, v, e) :: u.made }, fun _ => ⟨{ f with }, by rw [madeBy, if_neg hi]; rfl⟩,
      by rw [Mid.want]; exact map_of (using_eq W s a f i j _ (y := .echo i j v e) (.inr nofun))⟩
  | check j v e y =>
    refine ⟨fun _ => u, fun _ => ⟨f, rfl⟩, ?_⟩
    rw [Mid.want, if_pos (by_contra fun c => n ⟨i, κ, j, v, e, y, rfl, hi, fun w => c (.inl ((b j).2 w)), fun w => c (.inr w)⟩), answering, Functor.map_map]
    exact map_of (using_eq W s a f i j _ (y := .echo j i v e) (.inr nofun))
  | due v S y =>
    refine ⟨fun _ => u, fun _ => ⟨f, rfl⟩, ?_⟩
    rw [Mid.want, if_neg (by simp), answering, Functor.map_map]; simp only [mk']; rfl
  | expects v j y =>
    refine ⟨fun _ => u, fun _ => ⟨f, rfl⟩, ?_⟩
    rw [Mid.want, if_neg (by simp), answering, Functor.map_map, mk']; rfl
  | close l v S last m =>
    refine ⟨fun _ => closedBy u i κ l v S, fun _ => by unfold closedBy; split; exacts [⟨f, rfl⟩, ⟨{ f with }, rfl⟩], ?_⟩
    rw [Mid.want, if_neg (by simp)]
    simp only [Mid.close, answering, mk, mk', _root_.map_bind]
    refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
    have e : (merge u s a).held = [] := f.held
    by_cases g : u.Gave l v i
    · have g' : (merge u s a).Gave l v i := g
      cases last <;> simp only [closedBy, g, g', if_true, if_false, pure_bind, e, Bool.false_eq_true, false_and, List.lookup_nil, Option.elim_none,
        _root_.map_bind] <;> rfl
    · have g' : ¬ (merge u s a).Gave l v i := g
      cases last <;> simp only [closedBy, g, g', if_true, if_false, pure_bind, e, Bool.false_eq_true, false_and, List.lookup_nil, Option.elim_none,
        List.append_nil, _root_.map_bind, f.held] <;> rfl
theorem mid_eq (f : Flat u) (x : Svc G) (n : ¬ Blind s.vault.fallen u.made x) : ∃ F : x.Ans → Mid G,
    (∀ r, Flat (F r) ∧ (F r).made = madeBy s.vault.fallen x ++ u.made) ∧
      mid W false false false x (merge u s a) = (fun y => (y.1, merge (F y.1) y.2.1 y.2.2)) <$> (plain true).host W x (s, a) := by
  have one {γ : Type} (p : Atoms G γ) (g : γ → x.Ans × Chest G) (e : code W x s = g <$> p) (w : (plain true).pre x s a = pure a) (F : x.Ans → Mid G) :
      (fun y => (y.1, merge (F y.1) y.2.1 y.2.2)) <$> (plain true).host W x (s, a) =
        (fun y => ((g y).1, merge (F (g y).1) (g y).2 a)) <$> p.via ((plain true).run s a) := by
    rw [Way.host, w, pure_bind, e, Hop.via_map, Functor.map_map, Functor.map_map]
  cases x with
  | ora z | side z => exact ⟨fun _ => u, fun _ => ⟨f, rfl⟩, rfl⟩
  | pk j => exact ⟨fun _ => u, fun _ => ⟨f, rfl⟩, rfl⟩
  | ask x => exact ⟨fun _ => u, fun _ => ⟨f, rfl⟩, (map_of (@answer_eq G W u s a (Bad.of _) f x)).trans (one _ _ rfl rfl fun _ => u).symm⟩
  | more x => exact ⟨fun _ => u, fun _ => ⟨f, rfl⟩, (map_of (more_eq s a f x)).trans (one _ _ rfl rfl fun _ => u).symm⟩
  | fall j =>
    refine ⟨fun _ => u, fun _ => ⟨f, rfl⟩, ?_⟩
    by_cases c : j ∈ s.vault.fallen
    · exact (if_pos c).trans (one (pure ()) (fun _ => (s.store W j, s)) (if_pos c) (if_neg fun w => w.2 c) fun _ => u).symm
    have fl : (merge u s a).toChest.flowing j = [] := by rw [Chest.flowing, show (merge u s a).truth = [] from f.truth, show (merge u s a).offs = [] from f.offs]; rfl
    rw [mid, if_neg (by exact c), Chest.fell, fl, Way.host, show (plain true).pre (.fall j) s a = _ from if_pos ⟨rfl, c⟩, code, if_neg c]
    simp only [Hop.via_map, fell_via]
    simp only [List.mapM_nil, pure_bind, Bool.false_eq_true, if_false, bind_map_left, _root_.map_bind, map_pure,
      List.flatten_nil, List.append_nil, List.nil_append, Vault.fell, LawfulMonad.bind_assoc]
    rfl
  | wish i x =>
    by_cases c : Refused s.vault i x
    · refine ⟨fun _ => u, fun _ => ⟨f, ?_⟩, (if_pos c).trans (one (pure ()) (fun _ => (x.junk, s)) (if_pos c) rfl fun _ => u).symm⟩
      rcases x with ⟨κ, x⟩ | _ | _ | _ | _ <;> try rfl
      cases x <;> try rfl
      rw [madeBy, if_pos (c.resolve_right id)]; rfl
    have hi : i ∉ s.vault.fallen := fun w => c (.inl w)
    let := Bad.of s.vault.fallen.toFinset
    rw [show mid W false false false (.wish i x) (merge u s a) = (merge u s a).wish W false false false i x from if_neg c]
    cases x with
    | old κ x =>
      obtain ⟨F, h, e⟩ := want_eq W s a f i κ x hi (fun _ => mem_fallen) n
      exact ⟨F, h, e.trans (one _ _ (if_neg c) rfl F).symm⟩
    | cts y =>
      let F : Dig → Mid G := fun r => { u with seen := (.inr (.inr y), r) :: u.seen }
      exact ⟨F, fun _ => ⟨{ f with }, rfl⟩, Eq.trans rfl (one _ _ (if_neg c) rfl F).symm⟩
    | send w t j =>
      refine ⟨fun _ => u, fun _ => ⟨f, rfl⟩, Eq.trans ?_ (one _ id ((if_neg c).trans (LawfulFunctor.id_map _).symm) rfl fun _ => u).symm⟩
      show _ <$> Option.elim (s.sends.lookup _) _ _ = _ <$> Prog.via _ (Option.elim (s.sends.lookup _) _ _)
      cases s.sends.lookup _
      · refine congrArg (Prog.ask _) (funext fun m => congrArg Prog.ret ?_)
        by_cases d : j ∈ s.vault.fallen
        · simp only [id, if_pos d, if_pos (show j ∈ (merge u s a).vault.fallen from d)]; rfl
        · simp only [id, if_neg d, if_neg (show j ∉ (merge u s a).vault.fallen from d)]; rfl
      · rfl
    | flow j h rid out =>
      refine ⟨fun _ => u.note rid true, fun _ => ⟨{ f with }, rfl⟩, Eq.trans ?_ (one _ id ((if_neg c).trans (LawfulFunctor.id_map _).symm) rfl fun _ => u.note rid true).symm⟩
      rw [Mid.wish, if_neg (by simp)]; dsimp only; rw [if_neg (by simp), enter_merge]
      have f' : Flat (u.note rid true) := { f with }
      have v : (s.enter W i j h).vault = s.vault := by obtain ⟨_, _, e⟩ := s.enter_eq W i j h; rw [e]
      have r : (plain true).run (s.enter W i j h) a = (plain true).run s a := by
        obtain ⟨_, _, e⟩ := s.enter_eq W i j h; rw [e]; funext x; cases x <;> rfl
      have k := using_eq W (s.enter W i j h) a f' i j h (y := .run rid (pairOf i j)) (.inl rfl)
      rw [key, Chest.found_enter, v, r] at k
      rw [wishing, Hop.via_bind, _root_.map_bind]
      refine congr (congrArg _ k) (funext fun y => ?_)
      rw [Hop.via_map, Functor.map_map, ← v, ← r]
      exact map_of (answer_eq W (s.enter W i j h) a f' _)
    | wide w th =>
      let F : Vals → Mid G := fun _ => { u.note th true with asked := (i, w, th) :: u.asked }
      refine ⟨F, fun _ => ⟨{ f with }, rfl⟩, Eq.trans ?_ (one _ id ((if_neg c).trans (LawfulFunctor.id_map _).symm) rfl F).symm⟩
      rw [Mid.wish, if_neg (by simp)]; rfl

/-! ## Tags that no call has read -/
/-- The cell is no tag between standing parties that was not made. -/
def Safe (F : List (Party G)) (made : List (Made G)) : (Cell G ⊕ Extra G) ⊕ Ora → Prop
  | .inl (.inr (.echo h a b v e)) => a ∈ F ∨ b ∈ F ∨ (h, a, b, v, e) ∈ made | _ => True
def Unread (F : List (Party G)) (made : List (Made G)) (T : Tab (Below G)) : Prop := ∀ z, ¬ Safe F made z → T z = none
variable {F F' : List (Party G)} {made made' : List (Made G)}
theorem Unread.put (T : Tab (Below G)) (z v) (n : Safe F made z) (h : Unread F made T) : Unread F made (put T z v) := fun y m => by
  rw [put_ne _ _ fun (u : y = z) => m (u ▸ n)]; exact h y m
theorem Unread.mono {T : Tab (Below G)} (h : Unread F made T) (a : F ⊆ F') (b : made ⊆ made') : Unread F' made' T := fun z u =>
  h z fun w => u (by
    rcases z with (z | z) | z
    · trivial
    · cases z <;> first | exact w.imp (a ·) (.imp (a ·) (b ·)) | trivial
    · trivial)
theorem tie_only {p : Low G α} (h : Only (Safe F made) p) (d : ℝ≥0∞) :
    Tie (belowLaw G) (belowLaw G) (fun x y => x ≤ y + d) (fun T T' => T = T' ∧ Unread F made T) p p := by
  rintro K K' u T _ ⟨rfl, w⟩
  exact both_only Unread.put h (fun r T v => u r T T ⟨rfl, v⟩) T w
theorem tie_ends {p : Low G α} {L : α → Prop} (h : Only (Safe F made) p) (l : Leaves L p) (d : ℝ≥0∞) {K K' : α → Low G Bool}
    (u : ∀ a T, L a → Unread F made T → lazy (belowLaw G) (K a) T true ≤ lazy (belowLaw G) (K' a) T true + d) (T) (w : Unread F made T) :
    lazy (belowLaw G) (p >>= K) T true ≤ lazy (belowLaw G) (p >>= K') T true + d := by
  rw [← MoulinMajority.Sessions.via_call' p]
  exact tie_via (mean_le d) (fun y (q : Safe F made y) => tie_only (p := call y) ⟨q, fun _ => trivial⟩ d) h l
    (fun a T T' q w => by obtain ⟨rfl, w⟩ := w; exact u a T q w) T T ⟨rfl, w⟩
theorem safe_read (x) : Only (Safe F made) (Chest.read peek x) := by obtain ⟨k | n, y⟩ := x <;> exact ⟨trivial, fun _ => trivial⟩
theorem safe_value (z : Named G) : Only (Safe F made) (Chest.value peek z) := (safe_read _).bind fun _ => (safe_read _).bind fun _ => trivial
theorem safe_owned (o) (y : Keyed G) (h : ∀ a b v e, y = .echo a b v e → a ∈ F ∨ b ∈ F ∨ (o, a, b, v, e) ∈ made) : Only (Safe F made) (owned peek o y) := by
  cases y
  exacts [⟨trivial, fun _ => trivial⟩, ⟨h _ _ _ _ rfl, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
theorem safe_echo {x : Svc G} (n : ¬ Blind F made x) {h a b v e} (m : Echo F x h a b v e) :
    a ∈ F ∨ b ∈ F ∨ (h, a, b, v, e) ∈ madeBy F x ++ made := by
  rcases m with m | m | ⟨κ, rfl, rfl⟩ | ⟨κ, y, rfl, rfl⟩
  · exact .inl m
  · exact .inr (.inl m)
  · exact (Classical.em (a ∈ F)).imp id fun c => .inr (by rw [madeBy, if_neg c]; exact .head _)
  · exact by_contra fun c => n ⟨b, κ, a, v, e, y, rfl, fun w => c (.inr (.inl w)), fun w => c (.inl w), fun w => c (.inr (.inr w))⟩
theorem safe_run {s s' : Chest G} {a : Shown G} {x : Svc G} (o : ∀ z ∈ a, Sealed.Opened F z.1.1)
    (m : ∀ h a b v e, Echo s'.vault.fallen x h a b v e → a ∈ F ∨ b ∈ F ∨ (h, a, b, v, e) ∈ made) (y : Atom G) (f : Fit s' x y) :
    Only (Safe F made) ((plain true).run s a y) := by
  cases y with
  | ora | cell => exact ⟨trivial, fun _ => trivial⟩
  | extra c => exact ⟨by cases c <;> first | exact m _ _ _ _ _ f.2 | trivial, fun _ => trivial⟩
  | half => exact safe_read _
  | value => exact safe_value _
  | use z y => exact safe_owned _ y fun _ _ _ _ w => m _ _ _ _ _ (f.2.2.2 _ _ _ _ w)
  | keyed k y =>
    show Only _ (Option.elim (a.find? _) _ _)
    cases w : a.find? fun z => z.1.1 = y.pair ∧ z.2 = k with
    | none => exact ⟨trivial, fun _ => trivial⟩
    | some z =>
      refine safe_owned _ y ?_
      rintro b b' v e rfl
      have q := List.find?_some w
      have p := o z (List.mem_of_find?_eq_some w)
      rw [(of_decide_eq_true q).1] at p
      exact (opened_pair p).imp id .inl
def Alike (c : Ghost G) (s : Chest G × Shown G) (T : Tab (Below G)) (t : Mid G) (T' : Tab (Below G)) : Prop :=
  T = T' ∧ Inv W c s.1 ∧ (∀ z ∈ s.2, Sealed.Opened s.1.vault.fallen z.1.1) ∧ ∃ u, t = merge u s.1 s.2 ∧ Flat u ∧ Unread s.1.vault.fallen u.made T
theorem price (y : Mac) : avg (unif Mac) (fun v => if y = v then 1 else 0) ≤ .ofReal (1 / 2 ^ 256) := by
  simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single y fun b u => if_neg (Ne.symm u), if_pos rfl]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
  norm_num
theorem leaves_mapM {Z A : Type} {V : Z → Type} (f : A → α) (p : A → Prog Z V β) (l : List A) :
    Leaves (fun r => ∀ y ∈ r, ∃ z ∈ l, y.1 = f z) (l.mapM fun z => (f z, ·) <$> p z) := by
  induction l with
  | nil => exact nofun
  | cons z l ih =>
    rw [List.mapM_cons]
    exact leaves_bind (leaves_map (P := fun y => y.1 = f z) _ fun _ => rfl) fun y e => leaves_bind ih fun r w y' m =>
      (List.mem_cons.1 m).elim (fun q => ⟨z, .head _, q ▸ e⟩) fun m => (w y' m).imp fun _ q => ⟨.tail _ q.1, q.2⟩
theorem step (k : Keeps) (c : Ghost G) (x : Svc G) (s T t T') (K : x.Ans × Chest G × Shown G → Low G Bool) (K' : x.Ans × Mid G → Low G Bool)
    (ok : Ghost.Ok checks c x) (A : Alike W c s T t T') (h : ∀ r s T t T', Alike W (c.next checks x r) s T t T' →
      lazy (belowLaw G) (K (r, s)) T true ≤ lazy (belowLaw G) (K' (r, t)) T' true + (c.next checks x r).cost * .ofReal (1 / 2 ^ 256)) :
    lazy (belowLaw G) ((plain true).host W x s >>= K) T true ≤
      lazy (belowLaw G) (mid W false false false x t >>= K') T' true + c.cost * .ofReal (1 / 2 ^ 256) := by
  obtain ⟨s, a⟩ := s
  obtain ⟨rfl, inv, o, u, rfl, f, un⟩ := A
  obtain ⟨-, v, fit, ends, -⟩ := k G W checks c s x ok inv
  by_cases n : Blind s.vault.fallen u.made x
  · obtain ⟨i, κ, j, w, e, y, rfl, hi, hj, m⟩ := n
    have nr : ¬ Refused s.vault i (.old κ (.check j w e y)) := fun q => q.elim hi id
    have read : (key W s i j (κ j) (.echo j i w e)).via ((plain true).run s a) = peek (.echo (κ j) j i w e) := by
      rw [key]
      cases q : s.found W i j (κ j) with
      | none => exact owned_via s a true (κ j) (.echo j i w e)
      | some z =>
        obtain ⟨e₁, e₂, e₃, e₄⟩ := found_some W q
        rw [e₁, s.enter_known W (inv.used _ (ok.1 j (.head _) _ e₁) hi)] at e₄
        have hid : z.hidden := by_contra fun b => ((inv.fine z e₄).down b).elim (fun b => hi (e₂ ▸ b)) fun b => hj (e₃ ▸ b)
        rw [Option.elim, if_pos hid, via_atom, e₁]; rfl
    have l : (code W (.wish i (.old κ (.check j w e y))) s).via ((plain true).run s a) = (fun v => (decide (y = v), s)) <$> peek (.echo (κ j) j i w e) := by
      rw [code, if_neg nr, wishing, answering, Functor.map_map, Hop.via_map, read]; rfl
    have inv' : Inv W (c.next checks (.wish i (.old κ (.check j w e y))) false) s := ((l ▸ leaves_via ends ((plain true).run s a)) 0).1
    have nn := un (.inl (.inr (.echo (κ j) j i w e))) fun q => q.elim hj fun q => q.elim hi m
    have r : mid W false false false (.wish i (.old κ (.check j w e y))) (merge u s a) = pure (false, merge u s a) :=
      (if_neg nr).trans (if_neg fun q => q.elim (fun q => hj (mem_fallen.1 q)) m)
    have cost : (c.cost : ℝ≥0∞) * .ofReal (1 / 2 ^ 256) = (c.cost - 1 : ℕ) * .ofReal (1 / 2 ^ 256) + .ofReal (1 / 2 ^ 256) := by
      rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel (show 1 ≤ c.cost from ok.2.2.2)]
    rw [r, cost, Way.host, show (plain true).pre _ s a = pure a from rfl, pure_bind, l]
    refine (lazy_new (z := .inl (.inr (.echo (κ j) j i w e))) (fun v : Mac => K (decide (y = v), s, a)) nn).trans_le
      (le_trans ?_ (le_trans (add_le_add (h false (s, a) T _ T ⟨rfl, inv', o, u, rfl, f, un⟩) le_rfl) (add_assoc ..).le))
    rw [← fill_true (K (false, s, a)) nn]
    refine le_trans ?_ (add_le_add le_rfl (price y))
    refine le_of_le_of_eq (avg_le_avg fun v _ => ?_) (avg_sum (unif Mac) _ _)
    by_cases q : y = v
    · rw [if_pos q]; exact (PMF.coe_le_one _ _).trans le_add_self
    · rw [if_neg q, add_zero, decide_eq_false q]
  obtain ⟨F, hF, e⟩ := mid_eq W s a f x n
  rw [e, bind_map_left, Way.host, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  have tail (F₀ : List (Party G)) (sub : s.vault.fallen ⊆ F₀) (sup : ∀ s', After W s x s' → F₀ ⊆ s'.vault.fallen) (a' : Shown G)
      (o' : ∀ z ∈ a', Sealed.Opened F₀ z.1.1) (T) (un : Unread F₀ (madeBy s.vault.fallen x ++ u.made) T) :
      lazy (belowLaw G) (((fun y => (y.1, y.2, a')) <$> (code W x s).via ((plain true).run s a')) >>= K) T true ≤
        lazy (belowLaw G) (((fun y => (y.1, y.2, a')) <$> (code W x s).via ((plain true).run s a')) >>= fun y => K' (y.1, merge (F y.1) y.2.1 y.2.2)) T true +
          c.cost * .ofReal (1 / 2 ^ 256) := by
    rw [bind_map_left, bind_map_left]
    refine tie_via (mean_le _) (fun y q => tie_only (safe_run o' (fun _ _ _ _ _ m => ?_) y q) _) fit ends (fun r T T' q w => ?_) T T ⟨rfl, un⟩
    · exact (safe_echo n (v ▸ m)).imp (sub ·) (.imp (sub ·) id)
    exact (h r.1 (r.2, a') T _ T' ⟨w.1, q.1, fun z m => (o' z m).imp (sup _ q.2 ·) (sup _ q.2 ·), F r.1, rfl, (hF r.1).1,
      (hF r.1).2 ▸ w.2.mono (sup _ q.2) fun _ => id⟩).trans (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _))
  have still (w : (plain true).pre x s a = pure a) := tail _ (fun _ => id) (fun _ q => v ▸ q.fallen) a o T (un.mono (fun _ => id) (List.subset_append_right ..))
  cases x with
  | fall j =>
    by_cases b : j ∈ s.vault.fallen
    · have w : (plain true).pre (.fall j) s a = pure a := if_neg fun w => w.2 b
      rw [w]; exact still w
    rw [show (plain true).pre (.fall j) s a = _ from if_pos ⟨rfl, b⟩, bind_map_left, bind_map_left]
    refine tie_ends (Only.mapM' (fun z => (safe_value z).map (sign z, ·)) (showing s j)) (leaves_mapM sign (Chest.value peek) (showing s j)) _
      (fun l T q w => ?_) T (un.mono (F' := s.vault.fallen ++ [j]) (List.subset_append_left ..) fun _ => id)
    refine tail _ (List.subset_append_left ..) (fun s' q i m => (q.fell j rfl i).2 (by simpa using m)) _ (fun z m => ?_) T w
    rcases List.mem_append.1 m with m | m
    · exact (o z m).imp (List.mem_append_left _) (List.mem_append_left _)
    obtain ⟨y, m, e⟩ := q z m
    have := (of_decide_eq_true (List.mem_filter.1 m).2).2
    rw [e, sign]
    unfold Chest.mate at this
    split_ifs at this with c₁ c₂ c₃
    · cases this
    · exact Or.inl (by simp [c₂])
    · exact Or.inr (by simp [c₃])
    · cases this
  | _ => exact still rfl
theorem inv_first (P r m n k x) : Inv W (start P r m n) { vault := { keys := k }, ring := { seeds := x } } :=
  ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => ⟨nofun, fun ⟨_, e, _⟩ => nomatch e⟩, nofun, nofun⟩
end Tags
theorem guessed (k : Keeps) : Guessed := fun G W P r m n B g => by
  rw [tables, staged, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), Way.worth, starts]
  refine le_trans ?_ (add_le_add (lazy_drawn _ _ _).ge le_rfl)
  rw [← avg_plus]
  refine avg_le_avg fun κ _ => le_trans ?_ (add_le_add (lazy_drawn _ _ _).ge le_rfl)
  rw [← avg_plus]
  refine avg_le_avg fun x _ => along (l' := fun b (s : Mid G) => b && decide ((if false then s.Apart else s.Sound) ∧ (false → s.Clean)))
    (good_draw checks) (good_ask checks) (fun c x y => x ≤ y + c.cost * .ofReal (1 / 2 ^ 256)) (fun _ => mean_le _) (Tags.Alike W) (fun _ => False) (fun _ => False)
    nofun nofun nofun nofun (fun c a s T t T' A => ?_) (fun c x s T t T' K K' ok A h _ _ => Tags.step W k c x s T t T' K K' ok A h) (B ()) _ _ _ _ _ g
    ⟨rfl, Tags.inv_first .., nofun, { vault := { keys := κ }, ring := { seeds := x } }, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨-, -, -, u, rfl, -⟩ := A
  refine le_add_right (le_of_eq (congrArg (fun b => indB (a && b)) (decide_eq_decide.2 ?_)))
  simp only [Bool.false_eq_true, if_false, IsEmpty.forall_iff, and_true]; rfl
end MoulinMajority.Adaptive.Sealed.Keys.Veiled
