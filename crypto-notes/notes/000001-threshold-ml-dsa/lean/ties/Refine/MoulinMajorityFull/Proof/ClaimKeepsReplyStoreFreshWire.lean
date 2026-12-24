import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1
import Refine.MoulinMajorityFull.Proof.ClaimSideRelay
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
namespace Links
variable {G : Setup} {α β : Type}

theorem runC_leaf {Q σ : Type} {R : Q → Type} {P : α → Prop} {p : Common.Prog Q R α} (h : Leafs P p) (ch : Pick)
    (ans : (q : Q) → σ → Feed → R q × σ × Feed) (s : σ) (f : Feed) : P (runC ch ans p s f).1 := by
  induction p generalizing s f with
  | ret a => exact h
  | draw _ k ih => exact ih _ (h _) _ _
  | ask _ k ih => exact ih _ (h _) _ _

def Wl (x : W G α) (w : Wires G) (Q : Option α → Wires G → Prop) : Prop := Leafs (fun r => Q r.1 r.2) (x.run.run w)
variable {w : Wires G} {Q : Option β → Wires G → Prop}
theorem Wl.run {x : W G β} (h : Wl x w Q) (k : Kit G) (X : Tables) (ch : Pick) (b f) :
    Q (runW k X ch x w b f).1.1 (runW k X ch x w b f).1.2 := runC_leaf h ch _ b f
theorem Wl.mono {x : W G β} (h : Wl x w Q) {Q' : Option β → Wires G → Prop} (v : ∀ r w', Q r w' → Q' r w') : Wl x w Q' := by
  have := Leafs.map (f := id) (P' := fun r => Q' r.1 r.2) h fun a u => v a.1 a.2 u
  rwa [id_map] at this
theorem wl_pure {a : β} (h : Q (some a) w) : Wl (pure a) w Q := h
theorem wl_fail (h : Q none w) : Wl (failure : W G β) w Q := h
theorem wl_bind {x : W G α} {g : α → W G β} (h : Wl x w fun r w' => r.elim (Q none w') fun a => Wl (g a) w' Q) :
    Wl (x >>= g) w Q := by
  unfold Wl
  rw [show (x >>= g).run.run w = (x.run.run w >>= fun y => match y.1 with
      | some a => (g a).run.run y.2 | none => pure (none, y.2)) from by
    simp only [OptionT.run_bind, Option.elimM, StateT.run_bind]; congr 1; funext y; rcases y with ⟨_ | a, w'⟩ <;> rfl]
  exact Leafs.bind h fun ⟨r, w'⟩ u => by cases r <;> exact u
theorem wl_get {g : Wires G → W G β} (h : Wl (g w) w Q) : Wl (get >>= g) w Q := h
theorem wl_set {s : Wires G} {g : PUnit → W G β} (h : Wl (g ⟨⟩) s Q) : Wl (set s >>= g) w Q := h
theorem wl_modify {m : Wires G → Wires G} {g : PUnit → W G β} (h : Wl (g ⟨⟩) (m w) Q) : Wl (modify m >>= g) w Q := h
theorem wl_down {x : Vault G} {g : x.Reply → W G β} (h : ∀ y, Wl (g y) w Q) : Wl (MoulinMajority.down x >>= g) w Q := h
theorem wl_need {p : Prop} {g : Unit → W G β} (n : ¬ p → Q none w) (u : p → Wl (g ()) w Q) : Wl (need' p >>= g) w Q := by
  unfold need'; split_ifs with c
  exacts [u c, wl_fail (n c)]

def Still (sure : Prop) (x : W G α) (U : α → Prop) : Prop :=
  ∀ w, Wl x w fun r w' => w' = w ∧ (sure → r.isSome) ∧ ∀ a, r = some a → U a
variable {sure : Prop}
theorem wl_then {x : W G α} {U : α → Prop} {g : α → W G β} (u : Still sure x U) (n : ¬ sure → Q none w)
    (go : ∀ a, U a → Wl (g a) w Q) : Wl (x >>= g) w Q := wl_bind <| (u w).mono <| by
  rintro (_ | a) w' ⟨rfl, v, v'⟩
  exacts [n fun c => by simpa using v c, go a (v' a rfl)]
theorem wl_still {x : W G β} {U : β → Prop} (u : Still sure x U) (n : ¬ sure → Q none w) (go : ∀ a, U a → Q (some a) w) :
    Wl x w Q := (u w).mono <| by
  rintro (_ | a) w' ⟨rfl, v, v'⟩
  exacts [n fun c => by simpa using v c, go a (v' a rfl)]
theorem still_pure {a : α} {U : α → Prop} (u : U a) : Still sure (pure a : W G α) U :=
  fun _ => wl_pure ⟨rfl, fun _ => rfl, fun _ e => by cases e; exact u⟩
theorem still_fail {U : α → Prop} : Still False (failure : W G α) U := fun _ => wl_fail ⟨rfl, False.elim, nofun⟩
theorem still_bind {x : W G α} {V : α → Prop} {U : β → Prop} {g : α → W G β} (u : Still sure x V)
    (v : ∀ a, V a → Still sure (g a) U) : Still sure (x >>= g) U := fun w =>
  wl_then u (fun c => ⟨rfl, fun c' => (c c').elim, nofun⟩) fun a e => v a e w
abbrev Any (sure : Prop) (x : W G α) : Prop := Still sure x fun _ => True
theorem any_pure {a : α} : Any sure (pure a : W G α) := still_pure trivial
theorem any_bind {x : W G α} {U : β → Prop} {g : α → W G β} (u : Any sure x) (v : ∀ a, Still sure (g a) U) :
    Still sure (x >>= g) U := still_bind u fun a _ => v a
theorem any_map {x : W G α} (g : α → β) (u : Any sure x) : Any sure (g <$> x) := by
  rw [map_eq_pure_bind]; exact any_bind u fun _ => any_pure
theorem any_down (x : Vault G) : Any sure (MoulinMajority.down x) := fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => trivial⟩
theorem any_hash (s p) : Any sure (Hash (G := G) s p) := any_down _
theorem any_need (p : Prop) : Any False (need' p : W G Unit) := by
  unfold need'; split_ifs
  exacts [any_pure, still_fail]
theorem any_mapM {l : List α} {g : α → W G β} (u : ∀ a, Any sure (g a)) : Any sure (l.mapM g) := by
  induction l with
  | nil => exact any_pure
  | cons a l ih => rw [List.mapM_cons]; exact any_bind (u a) fun _ => any_bind ih fun _ => any_pure
theorem any_filterM {l : List α} {g : α → W G Bool} (u : ∀ a, Any sure (g a)) : Any sure (l.filterM g) := by
  have aux : ∀ (l acc : List α), Any sure (List.filterAuxM g l acc) := by
    intro l
    induction l with
    | nil => exact fun _ => any_pure
    | cons a l ih => exact fun _ => any_bind (u a) fun _ => ih _
  exact any_bind (aux _ _) fun _ => any_pure
theorem any_entry (l : Link G) (b : Message G) (f : MoulinMajority.Field G) : Any sure (l.entry b f) := by
  cases f <;> try exact any_pure
  simp only [Link.entry]
  split
  exacts [any_map _ (any_mapM fun _ => any_down _), any_map _ (any_mapM fun _ => any_down _), any_down _]
theorem any_message (l : Link G) (b : Message G) : Any sure (l.message b) := by
  refine any_map _ (any_mapM fun f => any_bind (any_entry l b f) fun x => ?_)
  split
  exacts [any_map _ (any_mapM fun _ => any_down _), any_map _ (any_mapM fun _ => any_down _), any_pure]
theorem any_spoiled (l : Link G) (x : Cut G) : Any sure (l.spoiled x) := by
  refine any_map _ (any_filterM fun ⟨⟨f, j⟩, y⟩ => ?_)
  dsimp only
  split
  exacts [any_map _ (any_down _), any_map _ (any_down _), any_pure]
def Alike (l l' : Link G) : Prop := l'.task = l.task ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧ l'.n = l.n
theorem still_keyed (k : Kit G) (l : Link G) (x : Cut G) (s : Wires G) : Still False (l.keyed k x s) (Alike l) := by
  unfold Link.keyed
  dsimp only
  split <;> refine any_bind (by first | exact any_pure | exact any_hash _ _) fun y =>
    any_bind (any_mapM fun ⟨⟨_, _⟩, _⟩ => any_bind (any_need _) fun _ => any_map _ (any_down _)) fun _ =>
      any_bind (any_mapM fun _ => any_map _ (any_down _)) fun _ => still_pure ⟨rfl, rfl, rfl, rfl⟩
theorem wl_hash {s p} {g : Bytes → W G β} (go : ∀ a, Wl (g a) w Q) : Wl (Hash s p >>= g) w Q := go
theorem wl_keyed {k : Kit G} {l : Link G} {x : Cut G} {s : Wires G} {g : Link G → W G β} (no : Q none w)
    (go : ∀ l₁, Alike l l₁ → Wl (g l₁) w Q) : Wl (l.keyed k x s >>= g) w Q := wl_then (still_keyed k l x s) (fun _ => no) go
theorem wl_put {Q : Option Bytes → Wires G → Prop} (l : Link G) (c : ℕ) (said : Response G)
    (u : ∀ b op y, Q (some y) { w with links := w.links.set c { l with last := b, isOpen := op } }) : Wl (l.put c said) w Q := by
  cases said
  case sent b => exact wl_modify (wl_still (sure := True) (any_message _ _) (fun n => (n trivial).elim) fun y _ => u _ _ y)
  all_goals exact wl_modify (wl_pure (u l.last false _))

def Next (l l' : Link G) : Prop := (l'.task = l.task ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit) ∧ l'.party = l.party ∧ l'.attempts = l.attempts ∧
  (l'.n = l.n + 1 ∨ l.task.slots ≠ 0 ∧ l'.n = 17)
theorem next_of {l l' : Link G} (a : l'.task = l.task) (b : l'.party = l.party) (c : l'.attempts = l.attempts) (d : l'.n = l.n + 1) :
    Next l l' := ⟨.inl a, b, c, .inl d⟩
def Replied (c : ℕ) (cm pr : Bytes) (s : Wires G) (y : Option Bytes) (s' : Wires G) : Prop :=
  (y = none ∧ s'.links = s.links ∧ ∀ l, s.links[c]? = some l → l.isOpen = false) ∨
  ∃ l l', s.links[c]? = some l ∧ l.isOpen = true ∧ s'.links = s.links.set c l' ∧
    ((y = none ∧ l'.isOpen = false) ∨ ((l.cut cm pr).isSome ∧ Next l l'))
section
variable {c : ℕ} {cm pr : Bytes} {s s₀ : Wires G} {l : Link G} {x : Cut G} (m : s.links[c]? = some l) (op : l.isOpen = true)
  (hx : l.cut cm pr = some x) (e₁ : s₀.links = s.links.set c { l with isOpen := false })
include m op hx e₁
theorem wl_put' (l₂ : Link G) (o₂ : Next l l₂) (s₁ : Wires G) (e : s₁.links = s₀.links) (said) :
    Wl (l₂.put c said) s₁ (Replied c cm pr s) := wl_put _ _ _ fun b op' y =>
  .inr ⟨l, { l₂ with last := b, isOpen := op' }, m, op, by show s₁.links.set c _ = _; rw [e, e₁, List.set_set],
    .inr ⟨by rw [hx]; rfl, o₂⟩⟩
theorem wl_post (l₁ : Link G) (o : Next l l₁) (r bad) : Wl (replyPost c l.task l₁ x r bad) s₀ (Replied c cm pr s) := by
  unfold replyPost
  refine wl_down fun _ => wl_down fun _ => wl_down fun _ => ?_
  dsimp only
  have pass : ∀ (P : Prop) [Decidable P] (hP : P → l.task.slots ≠ 0),
      Next l (if P then { l₁ with task := l.task.afterCommit, n := 17 } else l₁) := by
    intro P _ hP
    split_ifs with h
    · exact ⟨.inr ⟨hP h, rfl⟩, o.2.1, o.2.2.1, .inr ⟨hP h, rfl⟩⟩
    · exact o
  split
  · refine wl_modify (wl_put' m op hx e₁ _ ?_ _ ?_ _)
    · exact pass _ (fun h => h.2)
    · rfl
  · refine wl_put' m op hx e₁ _ ?_ _ rfl _
    exact pass _ (fun h => h.2)
theorem wl_wRest (k : Kit G) (bad) : Wl (wRest k l cm (replyPost c) s x bad) s₀ (Replied c cm pr s) := by
  have no : Replied c cm pr s none s₀ := .inr ⟨l, _, m, op, e₁, .inl ⟨rfl, rfl⟩⟩
  unfold wRest
  dsimp only
  repeat' first
    | ((with_reducible refine wl_post m op hx e₁ _ ?_ _ _); first | exact next_of rfl rfl rfl rfl | exact ‹Next l _›)
    | rw [pure_bind]
    | ((with_reducible refine wl_keyed no fun l₁ o => ?_); replace o : Next l l₁ := next_of o.1 o.2.1 o.2.2.1 o.2.2.2)
    | with_reducible refine wl_down fun _ => ?_
    | with_reducible refine wl_hash fun _ => ?_
    | split
end
theorem wl_reply (k : Kit G) (c : ℕ) (cm pr : Bytes) (s : Wires G) : Wl (act k (.reply c cm pr)) s (Replied c cm pr s) := by
  refine wl_get ?_
  split
  swap
  · next n => exact wl_fail (.inl ⟨rfl, rfl, fun l m => (n l m).elim⟩)
  rename_i l m
  rw [reply_pre_post, replyPre_eq]
  refine wl_get (wl_need (fun op => .inl ⟨rfl, rfl, fun l' m' => ?_⟩) fun op => wl_modify ?_)
  · rw [show s.links[c]? = some l' from m'] at m; cases m; simpa using op
  generalize e₀ : ({ s with links := s.links.set c { l with isOpen := false } } : Wires G) = s₀
  have e₁ : s₀.links = s.links.set c { l with isOpen := false } := by rw [← e₀]
  have no : Replied c cm pr s none s₀ := .inr ⟨l, _, m, op, e₁, .inl ⟨rfl, rfl⟩⟩
  split
  swap
  · exact wl_fail no
  rename_i x hx
  split
  · exact wl_then (sure := True) (any_entry _ _ _) (fun n => (n trivial).elim) fun _ _ => wl_need (fun _ => no) fun _ =>
      wl_then (sure := True) (any_spoiled _ _) (fun n => (n trivial).elim) fun _ _ => wl_wRest m op hx e₁ k _
  · exact wl_then (sure := True) (any_spoiled _ _) (fun n => (n trivial).elim) fun _ _ => wl_wRest m op hx e₁ k _

def Added (U : Link G → Prop) (s : Wires G) (y : Option Bytes) (s' : Wires G) : Prop :=
  (y = none ∧ s'.links = s.links) ∨ (y.isSome ∧ ∃ l, s'.links = s.links ++ [l] ∧ U l)
theorem set_snoc {γ : Type} (l : List γ) (a b : γ) : (l ++ [a]).set l.length b = l ++ [b] := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self]; rfl
theorem wl_rest (k : Kit G) (s : Wires G) (j parts t keys) : Wl (openRest k s j parts t keys) s
    (Added (fun l => l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0) s) := by
  have no : Added (fun l => l.task = t ∧ l.party = j ∧ l.attempts = 0 ∧ l.n = 0) s none s := .inl ⟨rfl, rfl⟩
  unfold openRest
  refine wl_down fun _ => wl_down fun _ => ?_
  split
  swap
  · exact wl_fail no
  refine wl_down fun _ => wl_then (sure := False) (any_mapM fun _ => any_bind (any_need _) fun _ => any_bind (any_down _) fun _ => ?_)
    (fun _ => no) fun _ _ => ?_
  · split
    exacts [any_pure, still_fail]
  dsimp only
  split
  on_goal 1 => refine wl_down fun _ => ?_
  all_goals
    exact wl_down fun _ => wl_then (sure := True) (any_mapM fun _ => any_down _) (fun n => (n trivial).elim) fun _ _ =>
      wl_modify (wl_put _ _ _ fun b op y => .inr ⟨rfl, _, set_snoc _ _ _, rfl, rfl, rfl, rfl⟩)
theorem wl_online (k : Kit G) (c : ℕ) (data : Bytes) (s : Wires G) : Wl (act k (.sign c data)) s (Added (fun _ => True) s) := by
  have no : Added (fun _ => True) s none s := .inl ⟨rfl, rfl⟩
  refine wl_get ?_
  split
  swap
  · exact wl_fail no
  split
  swap
  · exact wl_fail no
  refine wl_need (fun _ => no) fun _ => wl_down fun _ => wl_down fun _ => ?_
  split
  swap
  · exact wl_fail no
  exact wl_down fun _ => wl_set (wl_put _ _ _ fun b op y => .inr ⟨rfl, _, set_snoc _ _ _, trivial⟩)

def Closes (s s' : Wires G) : Prop :=
  s'.links.length = s.links.length ∧ ∀ (c : ℕ) (l : Link G), s'.links[c]? = some l → l.isOpen = true → s.links[c]? = some l
theorem closes_of {s s' : Wires G} (e : s'.links = s.links) : Closes s s' := ⟨by rw [e], fun _ _ u _ => e ▸ u⟩
theorem wl_other (k : Kit G) (x : ByteMove G) (s : Wires G) (h1 : ∀ j d, x ≠ .start j d) (h2 : ∀ c a b, x ≠ .reply c a b)
    (h3 : ∀ c d, x ≠ .sign c d) : Wl (act k x) s fun _ s' => Closes s s' := by
  have no : Closes s s := closes_of rfl
  cases x <;> simp only [act]
  case ora | fn => exact wl_fail no
  case committee => exact wl_get (wl_down fun _ => wl_need (fun _ => no) fun _ => wl_set (wl_pure (closes_of rfl)))
  case outside i ct y a d lo hi =>
    refine wl_get (wl_then (sure := True) (by cases y <;> exact any_hash _ _) (fun n => (n trivial).elim) fun _ _ =>
      wl_need (fun _ => no) fun _ => wl_set ?_)
    exact wl_still (sure := True) (any_down _) (fun n => (n trivial).elim) fun _ _ => closes_of rfl
  case hedge => exact wl_down fun _ => wl_pure no
  case refused c o =>
    refine wl_get ?_
    split
    swap
    · exact wl_fail no
    refine wl_need (fun _ => no) fun _ => ?_
    exact wl_still (sure := True) (any_map _ (any_mapM fun _ => any_down _)) (fun n => (n trivial).elim) fun _ _ => no
  case start => exact absurd rfl (h1 _ _)
  case reply => exact absurd rfl (h2 _ _ _)
  case sign => exact absurd rfl (h3 _ _)
  case abort c =>
    refine wl_get ?_
    split
    swap
    · exact wl_fail no
    rename_i l m
    refine wl_need (fun _ => no) fun _ => wl_modify (wl_down fun _ => ?_)
    have shut : Closes s { s with links := s.links.set c { l with isOpen := false } } := by
      refine ⟨List.length_set, fun c' l' u op => ?_⟩
      by_cases e : c = c'
      · subst e
        rw [List.getElem?_set_self'] at u
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 u
        cases op
      · rwa [List.getElem?_set_ne e] at u
    split
    exacts [wl_pure shut, wl_fail shut]
end Links
open Refine.MoulinMajorityFull.Links
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick) (s : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)

theorem wire_replied (c : ℕ) (cm pr : Bytes) :
    Replied c cm pr s (wireAt k X ch (.reply c cm pr) s b f).1 (wireAt k X ch (.reply c cm pr) s b f).2.1.1 :=
  (wl_reply k c cm pr s).run k X ch b f
theorem wire_signed (c : ℕ) (data : Bytes) :
    Added (fun _ => True) s (wireAt k X ch (.sign c data) s b f).1 (wireAt k X ch (.sign c data) s b f).2.1.1 :=
  (wl_online k c data s).run k X ch b f
theorem wire_started (j : Party G) (data : Bytes) :
    Added (fun l => l.party = j ∧ l.attempts = 0 ∧ l.n = 0 ∧ ∀ v K r more, decodeParts data = some (v :: [1] :: K :: r :: more) →
      l.task = .keygen (G.committee j)) s (wireAt k X ch (.start j data) s b f).1 (wireAt k X ch (.start j data) s b f).2.1.1 := by
  have some' := fun m => wireAt_start_some k X ch s b f j data (m := m)
  have e : runW k X ch (act k (.start j data)) s b f = runW k X ch (openWith s j data (openRest k s j)) s b f := by
    show runW k X ch (MoulinMajority.startRun k j data) s b f = _
    rw [opening_eq, runW_bind]; rfl
  change Added _ s (runW k X ch (act k (.start j data)) s b f).1.1 (runW k X ch (act k (.start j data)) s b f).1.2
  change ∀ m, (runW k X ch (act k (.start j data)) s b f).1.1 = some m → _ at some'
  rw [e, open_tests] at some' ⊢
  cases hT : testsOf X s j data with
  | none => exact .inl ⟨rfl, rfl⟩
  | some v =>
    obtain ⟨parts, t, keys⟩ := v
    simp only [hT] at some' ⊢
    rcases (wl_rest k s j parts t keys).run k X ch b f with u | ⟨u, l, e1, e2, e3, e4, e5⟩
    · exact .inl u
    refine .inr ⟨u, l, e1, e3, e4, e5, fun v K r more hd => ?_⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 u
    obtain ⟨parts', t', keys', hT', -, hj⟩ := some' m hm
    obtain ⟨-, rfl, -⟩ : parts' = parts ∧ t' = t ∧ keys' = keys := by simpa [eq_comm] using hT'
    obtain ⟨kd, kb, ros, sts, nm, more', ρ, hd', -, -, hc⟩ := testsOf_some hT
    rw [hd] at hd'
    have k1 : kd = 1 := by simp only [Option.some.injEq, List.cons.injEq] at hd'; exact hd'.2.1.1.symm
    subst k1
    rcases hc with ⟨-, -, -, -, -, -, rfl, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, _, _, u, -⟩ | ⟨_, _, _, _, u, -⟩
    · rw [e2]
      have : G.committee j = ρ := by simpa [Task.parties, Task.receivers, Setup.members] using (Finset.mem_sdiff.1 hj).1
      rw [this]
    · exact absurd u (by decide)
    · exact absurd u (by decide)
    · exact absurd u (by decide)
theorem wire_closes (x : ByteMove G) (h1 : ∀ j d, x ≠ .start j d) (h2 : ∀ c a b, x ≠ .reply c a b) (h3 : ∀ c d, x ≠ .sign c d) :
    Closes s (wireAt k X ch x s b f).2.1.1 := by
  cases x
  case ora => exact closes_of rfl
  case fn =>
    simp only [wireAt, Wires.answer]
    rw [map_eq_pure_bind, Msg.runC_bind]
    exact closes_of rfl
  all_goals exact (wl_other k _ s h1 h2 h3).run k X ch b f
end Refine.MoulinMajorityFull
