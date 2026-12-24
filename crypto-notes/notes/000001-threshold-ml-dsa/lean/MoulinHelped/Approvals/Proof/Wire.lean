import MoulinHelped.Proof.Approvals.CoreAll
import MoulinHelped.Proof.Approvals.WireAll
import MoulinHelped.Proof.CallWireFrame
import MoulinHelped.Proof.RealNSame
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals.Wire MoulinHelped.ByteBlame.Road MoulinMajority
variable {G : Setup} {β : Type} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {I : GameState G → Prop} {s s' : Wires G} {z z' : GameState G}

theorem wire_step (ok : k.Ok) (C : Steps o I) (i : Wire.Tied o h I s z) {x y} (d : Makes k o h x (s, z) y (s', z')) :
    Wire.Tied o h I s' z' ∧ Wrote o h x (s, z) y (s', z') := by
  cases x with
  | ora x => obtain ⟨_, _, ⟨rfl, rfl⟩, e, rfl⟩ := d; cases e; exact ⟨i, rfl, rfl⟩
  | fn f =>
    have (p : Prog (Vault G) Vault.Reply f.Ans) (u : ∀ y z', Path (Acts o h) p z y z' → z' = z ∧ Answers (G := G) h (.ask f) y)
        (d : Path (Acts o h) ((·, s) <$> p) z (y, s') z') : Wire.Tied o h I s' z' ∧ Wrote o h (.fn f) (s, z) y (s', z') := by
      obtain ⟨a, z₁, e₁, e₂, rfl⟩ := path_bind d
      cases e₂
      obtain ⟨rfl, v⟩ := u _ _ e₁
      exact ⟨i, rfl, by cases f <;> exact v⟩
    refine this _ (fun y z' e => ?_) d
    cases f with
    | hash x => obtain ⟨_, _, ⟨v, rfl⟩, rfl, rfl⟩ := e; exact ⟨rfl, v⟩
    | prf => obtain ⟨_, _, ⟨-, rfl⟩, rfl, rfl⟩ := e; exact ⟨rfl, trivial⟩
    | g w x =>
      obtain ⟨_, _, ⟨-, rfl⟩, e⟩ := e
      split_ifs at e
      · obtain ⟨_, _, ⟨-, rfl⟩, -, rfl⟩ := e; exact ⟨rfl, trivial⟩
      · exact ⟨e.2, trivial⟩
  | committee ρ data => exact wp_roster ok i ρ data _ _ _ d
  | outside j ct w a b lo hi => exact wp_outside (k := k) i j ct w a b lo hi _ _ _ d
  | start j data => exact wp_start ok C i j data _ _ _ d
  | reply c a b => exact wp_reply ok C i c a b _ _ _ d
  | abort c => exact wp_stop (k := k) C i c _ _ _ d
  | sign c data => exact wp_wave (k := k) C i c data _ _ _ d
  | hedge w n => exact wp_hedge (k := k) i w n _ _ _ d
  | refused c j => exact wp_refused (k := k) i c j _ _ _ d
def sid (t : Transcript G) : Dig := (t.reply 1).sid
/-- The number of the reply at which a run stores its share. -/
def storesAt : Task G → ℕ | .keygen _ => 31 | .reshare .. => 8 | _ => 0
/-- Runs keep their places and only hear more. -/
def Longer (E E' : List (Core.Place G)) : Prop := ∀ (e : ℕ) v, E[e]? = some v → ∃ v', E'[e]? = some v' ∧ Core.Later v v'
def Extends (z z' : GameState G) : Prop := Longer (early z) (early z') ∧ Longer (late z) (late z')
section
variable {E E' E'' : List (Core.Place G)}
theorem longer_of (e : E' = E) : Longer E E' := fun _ v m => ⟨v, e ▸ m, rfl, rfl, List.suffix_refl _⟩
theorem longer_add {a} (e : E' = E ++ [a]) : Longer E E' := fun n v m =>
  ⟨v, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1, m], rfl, rfl, List.suffix_refl _⟩
theorem longer_set {e : ℕ} {j d r} (a : E[e]? = some (j, d)) (b : E' = E.set e (j, ⟨d.task, r :: d.past⟩)) : Longer E E' := fun n v u => by
  by_cases c : e = n
  · subst c; obtain rfl := Option.some.inj (a.symm.trans u)
    exact ⟨(j, ⟨d.task, r :: d.past⟩), by rw [b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 a).1], rfl, rfl, List.suffix_cons _ _⟩
  · exact ⟨v, by rw [b, List.getElem?_set_ne c, u], rfl, rfl, List.suffix_refl _⟩
theorem Longer.trans (a : Longer E E') (b : Longer E' E'') : Longer E E'' := fun e v m =>
  let ⟨v', m', u⟩ := a e v m; let ⟨w, m'', u'⟩ := b e v' m'; ⟨w, m'', u'.1.trans u.1, u'.2.1.trans u.2.1, u.2.2.trans u'.2.2⟩
end
theorem Extends.refl : Extends z z := ⟨longer_of rfl, longer_of rfl⟩
theorem Extends.trans {z''} (a : Extends z z') (b : Extends z' z'') : Extends z z'' := ⟨a.1.trans b.1, a.2.trans b.2⟩
theorem Extends.run (a : Extends z z') {p v} (m : runAt z p = some v) : ∃ v', runAt z' p = some v' ∧ Core.Later v v' := by
  cases p
  exacts [a.1 _ v m, a.2 _ v m]
theorem late_same (e : z'.2 = z.2) : Longer (late z) (late z') := longer_of (by simp only [late, e])
theorem moved_extends {x y} (m : Moved x z y z') : Extends z z' := by
  cases x with
  | look => exact m ▸ .refl
  | start j t => exact ⟨m.2.elim (fun u => longer_of u.2) fun u => longer_add u.2.1, late_same m.1⟩
  | reply e r p =>
    rcases m with ⟨-, a, m⟩ | ⟨j, d, a, b, ⟨m, -⟩ | ⟨-, -, m, -⟩⟩
    exacts [⟨longer_of a, late_same m⟩, ⟨longer_set a b, late_same m⟩, ⟨longer_set a b, longer_add m⟩]
  | abort e => exact ⟨longer_of m.1, late_same m.2⟩
  | online x =>
    cases x with
    | ora => exact m ▸ .refl
    | look => exact m ▸ .refl
    | next e r p =>
      rcases m.2 with ⟨-, rfl⟩ | ⟨j, d, a, b, -⟩
      exacts [.refl, ⟨longer_of m.1, longer_set a b⟩]
    | sign e ts w =>
      rcases m.2.2 with ⟨-, rfl⟩ | ⟨-, j, d, -, -, b, -⟩
      exacts [.refl, ⟨longer_of m.1, longer_add b⟩]
    | fastSign e ts w x =>
      rcases m.2.2 with ⟨-, rfl⟩ | ⟨-, j, d, -, -, b, -⟩
      exacts [.refl, ⟨longer_of m.1, longer_add b⟩]
    | fastNext e r x =>
      rcases m.2.2 with ⟨-, rfl⟩ | ⟨j, d, a, -, b, -⟩
      exacts [.refl, ⟨longer_of m.1, longer_set a b⟩]
    | peek => exact m ▸ .refl
theorem path_extends (C : Steps o I) {p : Prog (Vault G) Vault.Reply β} {b} (d : Path (Acts o h) p z b z') (i : I z) : Extends z z' := by
  induction p generalizing z with
  | ret a => rw [d.2]; exact .refl
  | draw p f ih => obtain ⟨a, d⟩ := d; exact ih a d i
  | ask x f ih =>
    obtain ⟨y, z₁, a, d⟩ := d
    have same (e : z₁ = z) : Extends z z' := by subst e; exact ih y d i
    have does {x y'} (e : Does o x z y' z₁) : Extends z z' := let ⟨u, v⟩ := C _ _ _ _ i e; (moved_extends v).trans (ih y d u)
    cases x with
    | ora => exact same a.2
    | count => exact same a.2
    | look => exact same a.2.2
    | start => exact does a
    | sign => exact does a
    | step l r p =>
      have a' := acts_step a
      rcases e : l.runBelow with e' | e' <;> rw [e] at a'
      exacts [let ⟨_, a⟩ := a'; does a, a'.elim (fun ⟨_, a⟩ => does a) does]
    | fastSign => exact let ⟨_, a⟩ := a; does a
    | peek => exact same a
    | owed => exact same a
    | abort => exact a.elim same fun ⟨_, _, a⟩ => does a
    | audit => exact same a
    | sec => exact same a.2
theorem walk_path {ok P} {p : Prog (Vault G) Vault.Reply β} {b} (w : Walk ok P p) (d : Path (Acts o h) p z b z') : P b := by
  induction p generalizing z with
  | ret a => rw [d.1]; exact w
  | draw p f ih => obtain ⟨a, d⟩ := d; exact ih a (w a) d
  | ask x f ih => obtain ⟨y, z₁, -, d⟩ := d; exact ih y (w.2 y) d

/-- The wire found the share that a resharing reads under the name in the task's bytes. -/
def Found (s : Wires G) (t : Task G) (parts : List Bytes) : Prop :=
  ∀ S key ρ, t = .reshare S key ρ → ∃ x ∈ s.stored, x.2.1 = parts.getD 5 [] ∧ x.2.2.1 = key ∧
    S = Linking.Keep.seatsOf key.committee (parts.getD 4 [])
theorem opening_found (s : Wires G) {j data} (Φ Ψ : W G Bytes → Prop) (got : ∀ f : Wires G → W G Bytes, Φ (f s) → Ψ (get >>= f))
    (fail : Φ failure) (need : ∀ p q, Φ q → Φ (need' p >>= fun _ => q)) (hash : ∀ key f, (∀ y, Φ (f y)) → Φ (keyHash key >>= f))
    (go : ∀ parts v t keys, Found s t parts → Φ (launch k t s j parts v keys)) : Ψ (startRun k j data) := by
  unfold startRun
  refine got _ ?_
  split
  swap; · exact fail
  rename_i v kind K ro se name more e
  extract_lets home points jp
  have u (x : Task G × (Party G → ℕ)) (w : Found s x.1 (v :: [kind] :: [K] :: ro :: se :: name :: more)) : Φ (pure x >>= jp) := by
    refine (congrArg Φ ?_).mp (go _ v x.1 x.2 w)
    refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun c => congrArg (_ >>= ·) (funext fun y => ?_)))
    cases y <;> rfl
  have n : Φ (failure >>= jp) := fail
  clear_value jp
  split
  swap; · exact fail
  dsimp only
  split
  · exact need _ _ (u _ nofun)
  · exact hash _ _ fun _ => need _ _ (u _ nofun)
  · exact hash _ _ fun _ => need _ _ (u _ nofun)
  · rename_i x _ e₀
    have p := List.find?_some e₀
    simp only [decide_eq_true_eq] at p
    split
    exacts [hash _ _ fun _ => need _ _ (u _ fun _ _ _ c => by cases c; exact ⟨x, List.mem_of_find?_eq_some e₀, p.1, rfl, by rw [p.2.1]; rfl⟩), n]
  · exact n
/-- The party, the nonce and the first run of each link. -/
def mark (l : Link G) : Party G × Bytes × ℕ := (l.party, l.nonce, l.first)
def Quiet (s s' : Wires G) : Prop := s'.stored = s.stored ∧ (∀ l ∈ s'.links, Found s l.task l.parts) ∧ s.links.map mark <+: s'.links.map mark
theorem marks_set {L L' : List (Link G)} {l c} (u : L.map mark <+: L'.map mark) (v : (L.map mark)[c]? = some (mark l) ∨ L.length ≤ c) :
    L.map mark <+: (L'.set c l).map mark := by
  obtain ⟨t, e⟩ := u
  rw [List.map_set, ← e]
  rcases v with v | v
  · obtain ⟨lt, v⟩ := List.getElem?_eq_some_iff.1 v
    rw [List.set_append_left _ _ lt, ← v, List.set_getElem_self]; exact List.prefix_append ..
  · rw [List.set_append_right _ _ (by simpa using v)]; exact List.prefix_append ..
theorem quiet_set {l : Link G} (f : Found s l.task l.parts) (c) (v : (s.links.map mark)[c]? = some (mark l) ∨ s.links.length ≤ c) (u : Quiet s s') :
    Quiet s { s' with links := s'.links.set c l } :=
  ⟨u.1, fun x m => (List.mem_or_eq_of_mem_set m).elim (u.2.1 x) fun e => e ▸ f, marks_set u.2.2 v⟩
theorem quiet_add {l : Link G} (f : Found s l.task l.parts) (u : Quiet s s') : Quiet s { s' with links := s'.links ++ [l] } :=
  ⟨u.1, fun x m => (List.mem_append.1 m).elim (u.2.1 x) fun e => List.mem_singleton.1 e ▸ f, u.2.2.trans (by simp)⟩
theorem quiet_put {hit} {l : Link G} (f : Found s l.task l.parts) (x) : Pres hit (Quiet s) (l.put s.links.length x) := by
  cases x <;> first
    | exact pres_bind (pres_modify fun _ => quiet_set (by exact f) _ (.inr le_rfl)) fun _ _ => pres_message _
    | exact pres_bind (pres_modify fun _ => quiet_set (by exact f) _ (.inr le_rfl)) fun _ _ => pres_pure
theorem quiet_launch {hit t j parts v keys} (f : Found s t parts) : Pres hit (Quiet s) (launch k t s j parts v keys) := by
  unfold launch
  refine pres_bind pres_need fun _ _ => pres_bind pres_down fun c _ => pres_bind pres_down fun y _ => ?_
  split
  swap; · exact pres_fail
  refine pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun i => pres_bind pres_need fun _ _ => pres_bind pres_sec fun y _ => ?_) fun sent _ => ?_
  · split
    exacts [pres_pure, pres_fail]
  refine pres_ite (pres_bind pres_sec fun _ _ => ?_) ?_ <;>
  exact pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_bind (pres_modify fun _ => quiet_add (by exact f)) fun _ _ =>
    quiet_put (by exact f) _
theorem answer_quiet {hit : ℕ ⊕ ℕ → Prop} (x : ByteMove G) (nr : ∀ c a b, x ≠ .reply c a b) (i : Quiet s s)
    (hx : (∃ c, x = .abort c) ∨ (∃ c a, x = .sign c a) → ∀ a, hit a) : Walk (fun v => ∀ a, touch v a → hit a) (fun y => Quiet s y.2) (s.answer k x) := by
  have out {p : W G Bytes} (h : Pres hit (Quiet s) p) : Walk (fun v => ∀ a, touch v a → hit a) (fun y => Quiet s y.2) (p s) :=
    bind_pure (p s) ▸ (h s i).bind fun _ u => u.1
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, ct, y, a, b, lo, hi⟩ | ⟨j, data⟩ | ⟨c, common, own⟩ | c | ⟨c, data⟩ | ⟨y, n⟩ | ⟨c, o⟩
  · exact ⟨nofun, fun _ => i⟩
  · rcases f with f | ⟨w, y⟩ | ⟨a, b, c⟩
    · exact ⟨nofun, fun _ => i⟩
    · refine ⟨nofun, fun z => ?_⟩
      dsimp only; split_ifs
      exacts [⟨nofun, fun _ => i⟩, i]
    · exact ⟨nofun, fun _ => i⟩
  · exact out (pres_bind pres_get fun s' u => pres_bind pres_hash fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' u => pres_bind (P := fun _ => True) ?_ fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_sec)
    cases y <;> exact pres_hash
  · exact opening_found s (Pres _ (Quiet s)) (fun q => Walk _ _ (q s)) (fun f h => out (p := f s) h) pres_fail
      (fun _ _ h => pres_bind pres_need fun _ _ => h) (fun key _ h => pres_bind (pres_keyHash key) fun y _ => h y)
      fun _ _ _ _ f => quiet_launch f
  · exact (nr _ _ _ rfl).elim
  · show Walk _ _ ((match s.links[c]? with
      | some l => need' l.isOpen >>= fun _ => modify (fun s => { s with links := s.links.set c { l with isOpen := false } }) >>= fun _ =>
          down (.abort l) >>= fun y => match y with | some y => pure y | _ => failure
      | _ => failure : W G Bytes) s)
    rcases e : s.links[c]? with _ | l
    · exact i
    refine out (pres_bind pres_need fun _ _ => pres_bind (pres_modify fun _ => quiet_set (by exact i.2.1 l (List.mem_of_getElem? e)) c
      (.inl (by rw [List.getElem?_map, e]; rfl))) fun _ _ =>
      pres_bind (pres_down fun a _ => hx (.inl ⟨_, rfl⟩) a) fun y _ => ?_)
    cases y
    exacts [pres_fail, pres_pure]
  · rw [Wires.answer, MoulinHelped.act]
    refine (show ∀ f : Wires G → W G Bytes, Walk _ _ (f s s) → Walk _ _ ((get >>= f) s) from fun _ h => h) _ (out ?_)
    split
    swap; · exact pres_fail
    rename_i l e
    have f := i.2.1 l (List.mem_of_getElem? e)
    split
    swap; · exact pres_fail
    refine pres_bind pres_need fun _ _ => pres_bind pres_down fun _ _ => pres_bind pres_hash fun _ _ =>
      pres_ite (pres_bind (pres_down fun a _ => hx (.inr ⟨_, _, rfl⟩) a) fun y _ => ?_) (pres_bind (pres_down fun a _ => hx (.inr ⟨_, _, rfl⟩) a) fun y _ => ?_) <;>
    · dsimp only; split
      exacts [pres_bind (pres_set (quiet_add (by exact f) i)) fun _ _ => quiet_put (by exact f) _, pres_fail]
  · exact out (pres_bind pres_sec fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' _ => ?_)
    split
    swap; · exact pres_fail
    exact pres_bind pres_need fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_pure

variable (o h) in
/-- What a reply that the wire takes does to the link, to its run and to the list of stored shares. -/
structure Took (s : Wires G) (z : GameState G) (s' : Wires G) (z' : GameState G) (c : ℕ) (common : Bytes) (l L : Link G)
    (D : Transcript G) (r : Broadcast G) (y : Response G) : Prop where
  (link : s.links[c]? = some l) (links : s'.links = s.links.set c L) (run : runAt z l.runBelow = some (l.party, D))
  (step : Stepped z z' l.runBelow l.party D r y) (sid : r.sid = fun n : Fin 64 => (ridOf h l common).getD n 0)
  (aux : l.attempts = 0 → r.aux = common.map (·.val)) (place : L.runBelow = Wire.placed z z' l.runBelow) (flew : L.isOpen → Flew y)
  (plain : r.request.1 = []) (acts : ∃ l₂ p, l₂.runBelow = l.runBelow ∧ Acts o h (.step l₂ r p) z y z')
  parsed : ∃ cs, Linking.Keep.csOf l.task l.fields common = some cs ∧ r.list = ByteMove.Tie.listOf l.task cs
  marked : mark L = mark l
  drawn : l.n = 0 → l.attempts = 0 → ∃ b : Party G → Bytes, (l.task.partyList ++ l.task.receiverList).map b = pieces (.replicate (common.length / 64) 64) common ∧
    ∀ j, r.nonces j = match (if j ∉ G.corrupt then s.links.find? fun l => l.party = j ∧ b j = l.nonce else none) with
      | some l => .inl l.first | none => .inr (integer (b j))
  stored : ∃ K, s'.stored = (if (pubs z).length < (pubs z').length then ((pubs z').take 1).map fun x => (l.party, L.digest, x.2, K) else []) ++ s.stored
variable (o h) in
def Told (s : Wires G) (z : GameState G) (c : ℕ) (common : Bytes) (b : Option Bytes) (s' : Wires G) (z' : GameState G) : Prop :=
  (b = none ∧ s'.stored = s.stored ∧ z' = z) ∨ ∃ l L D r y, Took o h s z s' z' c common l L D r y
variable {c : ℕ} {l : Link G} {x : Cut G} {common private' : Bytes}
theorem still_owed (l : Link G) (r : Broadcast G) : Wire.Still o h True (l.owing r) fun l₂ => ∃ a b c, l₂ = { l with owed := a, extra := b, ctx := c } := by
  unfold Link.owing; split_ifs
  · exact still_bind (still_hash _ _) fun _ _ => still_map (still_down fun _ _ _ e => ⟨e, _, _, _, rfl⟩)
  · exact still_pure ⟨_, _, _, rfl⟩
  · exact still_map (still_down fun _ _ _ e => ⟨e, _, _, _, rfl⟩)
  · exact still_pure ⟨_, _, _, rfl⟩
theorem told_stepping (C : Steps o I) (i : Wire.Tied o h I s z) (m : s.links[c]? = some l) (cut : l.cut common private' = some x)
    {bad fm a l₁ s₀} (hm : l.attempts = 0 → fm = none) (y₁ : Wire.Ready h l l₁ common)
    (y₂ : l₁.runBelow = l.runBelow ∧ mark l₁ = mark l) (e₀ : s₀ = { s with links := s.links.set c { l with isOpen := false } }) :
    Wire.Wp o h (stepping l.task c x s common bad fm l₁ a) s₀ z (Told o h s z c common) := by
  obtain ⟨D, run, -⟩ := (i.rides l (List.mem_of_getElem? m)).run
  unfold stepping
  have r₁ : (l₁.common x s a common).sid = fun n : Fin 64 => (ridOf h l common).getD n 0 := by rw [← y₁.rid]; rfl
  have r₂ : (l₁.common x s a common).aux = common.map (·.val) := rfl
  have r₃ : (l₁.common x s a common).request.1 = [] := rfl
  have r₄ : (l₁.common x s a common).list = ByteMove.Tie.listOf l.task x.cs := by rw [← y₁.t]; rfl
  have r₅ (n : l.n = 0) (j) : (l₁.common x s a common).nonces j = match (if j ∉ G.corrupt then s.links.find? fun l => l.party = j ∧ x.bytes j = l.nonce else none) with
      | some l => .inl l.first | none => .inr (integer (x.bytes j)) := by simp only [Link.common, y₁.n, n, true_and]; rfl
  have y₅ : mark (primed x s common l₁ a) = mark l := y₂.2
  have y₃ : (primed x s common l₁ a).party = l.party := y₁.1
  have y₄ : (primed x s common l₁ a).runBelow = l.runBelow := y₂.1
  dsimp only
  generalize l₁.common x s a common = r at r₁ r₂ r₃ r₄ r₅ ⊢
  generalize primed x s common l₁ a = l₀ at y₃ y₄ y₅ ⊢
  refine wp_then (sure := True) (still_owed l₀ _) (fun n => (n trivial).elim) ?_
  rintro l₂ ⟨ow, ex, cx, e₂⟩
  replace y₃ : l₂.party = l.party := by rw [e₂]; exact y₃
  replace y₄ : l₂.runBelow = l.runBelow := by rw [e₂]; exact y₄
  replace y₅ : mark l₂ = mark l := by rw [e₂]; exact y₅
  clear e₂
  unfold ByteBlame.Road.stepped
  refine wp_down ?_
  rintro before z₁ ⟨b₁, b₂, rfl⟩
  refine wp_down fun y z' d => ?_
  obtain ⟨u, S⟩ := Wire.stepped C i.core run ((congrArg (·.1) (Linking.Keep.marked_wave _ r)).trans r₃) (by rw [← y₄]; exact acts_step d)
  refine wp_down ?_
  rintro now z₂ ⟨n₁, n₂, rfl⟩
  have f₇ := (after'_fields l.task l₂ r before.1 now.1).2.2.2.2.1
  have e₈ : (after' l.task l₂ r before.1 now.1).runBelow = Wire.placed z₁ z₂ l.runBelow := by rw [← y₄]; unfold Wire.placed; rw [← b₁, ← n₁]; rfl
  have f₈ : mark (after' l.task l₂ r before.1 now.1) = mark l := by rw [← y₅]; unfold after'; dsimp only; split_ifs <;> rfl
  generalize after' l.task l₂ r before.1 now.1 = L at f₇ e₈ f₈ ⊢
  have put (s₁ : Wires G) (links : s₁.links = s.links.set c { l with isOpen := false }) (recs : s₁.stored =
      (if (pubs z₁).length < (pubs z₂).length then ((pubs z₂).take 1).map fun x => (l.party, L.digest, x.2, l₂.keys) else []) ++ s.stored) :
      Wire.Wp o h (L.put c (l₂.deposits y)) s₁ z₂ (Told o h s z₁ c common) :=
    wp_put (U := fun _ => True) _ _ _ (fun b _ => still_message L b) fun b' b op v₁ _ _ => .inr ⟨l, { L with last := b, isOpen := op }, D, marked fm r, y,
      m, by show s₁.links.set c _ = _; rw [links, List.set_set], run, S, (Linking.Keep.marked_rid ..).trans r₁, fun v => by rw [hm v]; exact r₂, e₈, fun w => (flew_deposits ..).1 (v₁ w),
      (congrArg (·.1) (Linking.Keep.marked_wave _ r)).trans r₃, ⟨_, _, y₄, d⟩,
      ⟨_, (Linking.Keep.cut_parts cut).1, (Linking.Keep.marked_list ..).trans r₄⟩, f₈,
      fun n c => ⟨_, nonces_eq (i.reads l (List.mem_of_getElem? m)).1 n c cut, fun j => (congrFun (Linking.Keep.marked_nonces ..) j).trans (r₅ n j)⟩, _, recs⟩
  subst e₀
  have p₁ : before.2 = pubs z₁ := b₂
  have p₂ : now.2 = pubs z₂ := n₂
  rw [p₁, p₂]
  by_cases g : (pubs z₁).length < (pubs z₂).length
  · rw [if_pos g]; exact wp_modify (put _ rfl (by rw [if_pos g, ← y₃, f₇]))
  · rw [if_neg g]; exact put _ rfl (by rw [if_neg g]; rfl)
theorem told_testing (C : Steps o I) (i : Wire.Tied o h I s z) (m : s.links[c]? = some l) (cut : l.cut common private' = some x)
    {s₀} (e₀ : s₀ = { s with links := s.links.set c { l with isOpen := false } }) :
    Wire.Wp o h (ByteBlame.Road.testing k c x s common l) s₀ z (Told o h s z c common) := by
  have no : Told o h s z c common none s₀ z := .inl ⟨rfl, by rw [e₀], rfl⟩
  have audit {bad fm rid l₁} (hm : l.attempts = 0 → fm = none) (y₁ : Wire.Ready h l l₁ common) (y₂ : l₁.runBelow = l.runBelow ∧ mark l₁ = mark l) :
      Wire.Wp o h (auditing l.task c x s common bad fm rid l₁) s₀ z (Told o h s z c common) := by
    unfold auditing
    by_cases g : l₁.n = 3 ∧ l.task.attempts ≠ 0
    · rw [if_pos g]; exact wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => told_stepping C i m cut hm y₁ y₂ e₀
    · rw [if_neg g]; exact told_stepping C i m cut hm y₁ y₂ e₀
  have view {bad rid} (e : rid = ridOf h l common) : Wire.Wp o h (viewing k c x s common bad l rid) s₀ z (Told o h s z c common) := by
    unfold viewing
    refine wp_then (sure := True) (still_facts l x s common) (fun n => (n trivial).elim) fun fm hm => ?_
    unfold sealing
    refine wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun dg v => ?_
    dsimp only
    by_cases n : l.n + 1 = 1
    · rw [if_pos n]
      refine wp_then (still_keyed _ _ _ _) (fun _ => no) ?_
      rintro _ ⟨keys, runs, apart, rfl⟩
      exact audit hm ⟨rfl, rfl, rfl, rfl, rfl, e, fm, hm, e ▸ v⟩ ⟨rfl, rfl⟩
    · rw [if_neg n]; exact audit hm ⟨rfl, rfl, rfl, rfl, rfl, e, fm, hm, e ▸ v⟩ ⟨rfl, rfl⟩
  unfold ByteBlame.Road.testing
  refine wp_then (sure := True) (still_spoiled _ _) (fun n => (n trivial).elim) fun bad _ => ?_
  by_cases n : l.n = 0
  · rw [if_pos n]
    refine wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun rid v => view ?_
    rw [v, nonces_eq (i.reads l (List.mem_of_getElem? m)).1 n ((i.rides l (List.mem_of_getElem? m)).zero n).1 cut]
    exact (if_pos n).symm
  · rw [if_neg n]; exact view (if_neg n).symm
theorem told_reply (C : Steps o I) (i : Wire.Tied o h I s z) (c common private') :
    Wire.Wp o h (MoulinHelped.act k (.reply c common private')) s z (Told o h s z c common) := by
  refine Wire.wp_get ?_
  split
  swap; · exact wp_fail (.inl ⟨rfl, rfl, rfl⟩)
  rename_i l m
  rw [reply_eq]
  by_cases op : l.isOpen = true
  swap; · exact Wire.wp_get (Wire.wp_need (.inl ⟨rfl, rfl, rfl⟩) fun v => (op v).elim)
  refine Wire.wp_get ?_
  rw [show need' (G := G) (l.isOpen = true) = pure () from if_pos op]
  show Wire.Wp o h ((l.cut common private').elim failure _) { s with links := s.links.set c { l with isOpen := false } } z _
  rcases cut : l.cut common private' with _ | x
  · exact wp_fail (.inl ⟨rfl, rfl, rfl⟩)
  have test := told_testing (k := k) C i m cut rfl
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test, wp_then (sure := True) (still_entry _ _ _) (fun n => (n trivial).elim) fun _ _ => Wire.wp_need (.inl ⟨rfl, rfl, rfl⟩) fun _ => test]
end MoulinHelped.Approvals.Exact
