import MoulinMajority.Adaptive.OnBytes.Proof.LinkLaterWalk
/-! # Each move but a fall keeps the links of the first replies -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l L : Link G} {c : ℕ}
namespace Late

theorem get_set {n l'} (m : s.links[c]? = some l) (u : (s.links.set c L)[n]? = some l') : n = c ∧ l' = L ∨ n ≠ c ∧ s.links[n]? = some l' := by
  have lt := (List.getElem?_eq_some_iff.1 m).1
  simp only [List.getElem?_set] at u; split_ifs at u with v
  exacts [.inl ⟨v.symm, (Option.some.inj u).symm⟩, .inr ⟨Ne.symm v, u⟩]
theorem mem_set {n l'} (u : s.links[n]? = some l') (d : n ≠ c) : l' ∈ s.links.set c L :=
  List.mem_of_getElem? ((List.getElem?_set_ne d.symm).trans u)
theorem self_set (m : s.links[c]? = some l) : L ∈ s.links.set c L := List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 m).1)
theorem later_off {μ μ' : Watch G} {y} (h : μ.Later y l) (a : μ'.seconds.lookup y.1 = μ.seconds.lookup y.1) (b : μ'.wides.lookup y.1 = μ.wides.lookup y.1) :
    μ'.Later y l := by unfold Watch.Later at *; rwa [a, b]
/-- A link before signing moves on, and the watch changes at its run alone. -/
theorem lat_update {s' : Wires G} (t : Lat s σ) (m : s.links[c]? = some l) (a : l.attempts = 0) (a' : L.attempts = 0) (f : L.first = l.first)
    (sub : σ.2.firsts ⊆ σ'.2.firsts) (new : ∀ y ∈ σ'.2.firsts, y ∈ σ.2.firsts ∨ y.1 = l.first)
    (off : ∀ e ≠ l.first, σ'.2.seconds.lookup e = σ.2.seconds.lookup e ∧ σ'.2.wides.lookup e = σ.2.wides.lookup e)
    (here : ∀ y ∈ σ'.2.firsts, y.1 = l.first → σ'.2.Later y L) (some' : L.rid.isSome → ∃ y ∈ σ'.2.firsts, y.1 = l.first)
    (e : s'.links = s.links.set c L) : Lat s' σ' := by
  unfold Lat; rw [e]
  refine ⟨fun y my => ?_, fun l' ml a₁ r => ?_, fun n n' l₁ l₂ u v a₁ a₂ w => ?_⟩
  · by_cases q : y.1 = l.first
    · exact ⟨L, self_set m, a', here y my q⟩
    obtain ⟨l', ml, a₁, h⟩ := t.1 y ((new y my).resolve_right q)
    obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    refine ⟨l', mem_set u fun d => q ?_, a₁, later_off h (off _ q).1 (off _ q).2⟩
    subst d; obtain rfl := Option.some.inj (u.symm.trans m); exact h.1.symm
  · obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    rcases get_set m u with ⟨-, rfl⟩ | ⟨d, u⟩
    · obtain ⟨y, my, q⟩ := some' r; exact ⟨y, my, here y my q⟩
    · obtain ⟨y, my, h⟩ := t.2.1 l' (List.mem_of_getElem? u) a₁ r
      have q : y.1 ≠ l.first := fun q => d (t.2.2 _ _ _ _ u m a₁ a (h.1.trans q))
      exact ⟨y, sub my, later_off h (off _ q).1 (off _ q).2⟩
  · rcases get_set m u with ⟨rfl, rfl⟩ | ⟨-, u'⟩ <;> rcases get_set m v with ⟨e', rfl⟩ | ⟨-, v'⟩
    exacts [e'.symm, t.2.2 _ _ _ _ m v' a a₂ (f.symm.trans w), e' ▸ t.2.2 _ _ _ _ u' m a₁ a (w.trans f), t.2.2 _ _ _ _ u' v' a₁ a₂ w]
/-- The fields that Later reads. -/
def face (l : Link G) := (l.first, l.rid, l.party, l.sid, l.keys, l.runs, l.seeds, l.apart, l.ditherSalt, l.wide, l.runBelow, l.attempts)
theorem later_face {μ : Watch G} {y} (h : μ.Later y l) (e : face L = face l) : μ.Later y L := by
  simp only [face, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, -⟩ := e
  unfold Watch.Later at *; rwa [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
theorem mine (t : Lat s σ) (m : s.links[c]? = some l) (a : l.attempts = 0) {y} (my : y ∈ σ.2.firsts) (q : y.1 = l.first) : σ.2.Later y l := by
  obtain ⟨l', ml, a₁, h⟩ := t.1 y my
  obtain ⟨n, u⟩ := List.getElem?_of_mem ml
  obtain rfl := t.2.2 _ _ _ _ u m a₁ a (h.1.trans q)
  obtain rfl := Option.some.inj (u.symm.trans m); exact h
theorem lat_signing {s' : Wires G} (t : Lat s σ) (m : s.links[c]? = some l) (a : l.attempts ≠ 0) (a' : L.attempts ≠ 0) (e : s'.links = s.links.set c L) :
    Lat s' σ := by
  unfold Lat; rw [e]
  refine ⟨fun y my => ?_, fun l' ml a₁ r => ?_, fun n n' l₁ l₂ u v a₁ a₂ w => ?_⟩
  · obtain ⟨l', ml, a₁, h⟩ := t.1 y my
    obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    refine ⟨l', mem_set u fun d => a ?_, a₁, h⟩
    subst d; obtain rfl := Option.some.inj (u.symm.trans m); exact a₁
  · obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    rcases get_set m u with ⟨-, rfl⟩ | ⟨d, u⟩
    exacts [(a' a₁).elim, t.2.1 l' (List.mem_of_getElem? u) a₁ r]
  · rcases get_set m u with ⟨rfl, rfl⟩ | ⟨-, u'⟩ <;> rcases get_set m v with ⟨e', rfl⟩ | ⟨-, v'⟩
    exacts [e'.symm, (a' a₁).elim, (a' a₂).elim, t.2.2 _ _ _ _ u' v' a₁ a₂ w]
theorem lat_face {s' : Wires G} (t : Lat s σ) (m : s.links[c]? = some l) (e : s'.links = s.links.set c L) (f : face L = face l) : Lat s' σ := by
  have a' : L.attempts = l.attempts := congrArg (·.2.2.2.2.2.2.2.2.2.2.2) f
  by_cases a : l.attempts = 0
  · refine lat_update t m a (a'.trans a) (congrArg (·.1) f) (fun _ m => m) (fun _ m => .inl m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun y my q => later_face (mine t m a my q) f) (fun r => ?_) e
    obtain ⟨y, my, h⟩ := t.2.1 l (List.mem_of_getElem? m) a ((congrArg (·.2.1) f : L.rid = l.rid) ▸ r)
    exact ⟨y, my, h.1.symm⟩
  · exact lat_signing t m a (a' ▸ a) e
theorem lat_append {s' : Wires G} (t : Lat s σ) (n : L.attempts = 0 → L.rid = none ∧ ∀ l ∈ s.links, l.attempts = 0 → l.first ≠ L.first)
    (e : s'.links = s.links ++ [L]) : Lat s' σ := by
  unfold Lat; rw [e]
  have get {i l'} (u : (s.links ++ [L])[i]? = some l') : s.links[i]? = some l' ∨ i = s.links.length ∧ l' = L := by
    rcases lt_or_ge i s.links.length with h | h
    · exact .inl (by rwa [List.getElem?_append_left h] at u)
    · rw [List.getElem?_append_right h, List.getElem?_singleton] at u; split_ifs at u with w
      exact .inr ⟨by omega, (Option.some.inj u).symm⟩
  refine ⟨fun y my => (t.1 y my).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩, fun l' ml a₁ r => ?_, fun i i' l₁ l₂ u v a₁ a₂ w => ?_⟩
  · rcases List.mem_append.1 ml with ml | ml
    · exact t.2.1 l' ml a₁ r
    · obtain rfl := List.mem_singleton.1 ml; rw [(n a₁).1] at r; cases r
  · rcases get u with u' | ⟨rfl, rfl⟩ <;> rcases get v with v' | ⟨e', e''⟩
    · exact t.2.2 _ _ _ _ u' v' a₁ a₂ w
    · subst e''; exact ((n a₂).2 _ (List.mem_of_getElem? u') a₁ w).elim
    · exact ((n a₁).2 _ (List.mem_of_getElem? v') a₂ w.symm).elim
    · exact e'.symm
theorem wk_put_last {y} (t : Lat s σ) (n : L.attempts = 0 → L.rid = none ∧ ∀ l ∈ s.links, l.attempts = 0 → l.first ≠ L.first) :
    Wk k g (L.put s.links.length y) { s with links := s.links ++ [L] } σ :=
  wk_put L fun b op => lat_face (c := s.links.length) (l := L) (lat_append (s' := { s with links := s.links ++ [L] }) t n rfl) (by simp) rfl rfl

theorem wk_start (i : Inv k g s σ) (t : Lat s σ) (j data) : Wk k g (startRun k j data) s σ := by
  have old : ∀ l ∈ s.links, l.first < (wd σ).runs.length := fun l m => i.1.first_lt (o := stat (back l)) (List.mem_map_of_mem m)
  have rest {σ₁ : Mach G} (al : Alike σ σ₁) (version : Bytes) (parts : List Bytes) (tk : Task G) (keys : Party G → ℕ) : Wk k g (do
      need' (version = text "moulin-m-1")
      let c ← down .count
      let .sent b ← down (.start j tk) | failure
      let l : Link G := { party := j, task := tk, parts := parts, runBelow := .inl c, first := c, keys := keys }
      down (.sec (.source (k.host j)))
      let sent ← ((l.fields.filter (j ∈ ·.senders tk)).flatMap (·.targets tk j)).mapM fun i => do
        let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (3 + 1568 * (G.point i - 1))).take 1568
        need' (k.K.key key)
        let some y ← down (.sec (.enc (if i ∈ s.fallen then .inr key else .inl (k.host i)))) | failure
        pure (i, y)
      if tk.attempts = 0 then down (.sec (.source (k.host j)))
      let nonce ← down (.sec .nonce)
      let seeds ← (List.range (if j ∈ tk.rounders then tk.candidates else 0)).mapM fun _ => down (.sec .seed)
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify fun s => { s with links := s.links ++ [l] }
      l.put s.links.length (.sent b)) s σ₁ := by
    have t₁ := lat_congr (s' := s) t al.2
    refine wk_need t₁ fun _ => wk_down fun c σ₂ d₂ => wk_down fun y σ₃ d₃ => ?_
    have ec : c = (wd σ).runs.length := d₂.1.2.trans (congrArg (·.w.runs.length) al.1)
    have t₃ : Lat s σ₃ := lat_congr (lat_congr (s' := s) t₁ (does_mu d₂)) (does_mu d₃)
    split
    swap; · exact wk_fail t₃
    refine wk_hush hush_down t₃ fun _ σ₄ a₄ _ => ?_
    have t₄ := lat_congr (s' := s) t₃ a₄.2
    refine wk_hush (hush_mapM (fun i => hush_bind hush_need fun _ => hush_bind hush_down fun y => ?_) _) t₄ fun sent σ₅ a₅ _ => ?_
    · split
      exacts [hush_pure, hush_fail]
    have t₅ := lat_congr (s' := s) t₄ a₅.2
    refine wk_join (q := pure ()) (hush_ite (fun _ => hush_down) fun _ => hush_pure) t₅ fun _ σ₆ a₆ _ => ?_
    have t₆ := lat_congr (s' := s) t₅ a₆.2
    refine wk_hush hush_down t₆ fun nonce σ₇ a₇ _ => ?_
    have t₇ := lat_congr (s' := s) t₆ a₇.2
    refine wk_hush (hush_mapM (fun _ => by exact hush_down) _) t₇ fun seeds σ₈ a₈ _ => wk_modify ?_
    exact wk_put_last (lat_congr (s' := s) t₇ a₈.2) fun _ => ⟨rfl, fun l m _ => ec ▸ (old l m).ne⟩
  unfold startRun
  refine wk_get ?_
  split
  swap; · exact wk_fail t
  dsimp only
  split
  swap; · exact wk_fail t
  split
  · exact wk_need t fun _ => rest ⟨rfl, rfl⟩ _ _ _ _
  · exact wk_hush (hush_keyHash _) t fun _ σ₁ a _ => wk_need (lat_congr t a.2) fun _ => rest a _ _ _ _
  · exact wk_hush (hush_keyHash _) t fun _ σ₁ a _ => wk_need (lat_congr t a.2) fun _ => rest a _ _ _ _
  · split
    swap; · exact wk_fail t
    exact wk_hush (hush_keyHash _) t fun _ σ₁ a _ => wk_need (lat_congr t a.2) fun _ => rest a _ _ _ _
  · exact wk_fail t
theorem wk_sign (t : Lat s σ) (c data) : Wk k g (act k (.sign c data)) s σ := by
  refine wk_get ?_
  rcases s.links[c]? with _ | l
  · exact wk_fail t
  dsimp only
  split
  swap; · exact wk_fail t
  refine wk_need t fun _ => wk_hush (hush_soft trivial) t fun _ σ₁ a₁ _ => wk_down fun y σ₂ d => ?_
  have t₂ : Lat s σ₂ := lat_congr (lat_congr (s' := s) t a₁.2) (does_mu d)
  split
  swap; · exact wk_fail t₂
  have ne := sign_ne d.1.2
  refine wk_hush (hush_hash _ _) t₂ fun _ σ₃ a₃ _ => wk_set ?_
  exact wk_put_last (lat_congr (s' := s) t₂ a₃.2) fun a => (ne (List.map_eq_nil_iff.2 (List.length_eq_zero_iff.1 a))).elim
theorem wk_abort (t : Lat s σ) (c) : Wk k g (act k (.abort c)) s σ := by
  refine wk_get ?_
  rcases m : s.links[c]? with _ | l
  · exact wk_fail t
  refine wk_need t fun _ => wk_modify (wk_down fun y σ₁ d => ?_)
  have t₁ : Lat { s with links := s.links.set c { l with isOpen := false } } σ₁ := lat_congr (lat_face (s' := { s with links := s.links.set c { l with isOpen := false } }) (L := { l with isOpen := false }) t m rfl rfl) (does_mu d)
  rcases y with _ | y
  exacts [wk_fail t₁, t₁]
theorem lookup_off {β : Type} {e e' : ℕ} (n : e' ≠ e) (x : β) (l : List (ℕ × β)) : ((e, x) :: l).lookup e' = l.lookup e' := by
  rw [List.lookup_cons, show (e' == e) = false by simpa using n]
theorem lat_after {σ₆ σ₇ : Mach G} {s₂ : Wires G} {l' : Link G} {r p y} (i : Inv k g s σ) (t : Lat s σ) (m : s.links[c]? = some l) (o : l.isOpen)
    (al : Alike σ σ₆) (d : Does k g (.step l' r p) σ₆ y σ₇)
    (h1 : l'.first = l.first ∧ l'.party = l.party ∧ l'.seeds = l.seeds ∧ l'.runBelow = l.runBelow ∧ l'.attempts = l.attempts ∧ l'.n = l.n + 1)
    (h2 : l.n ≠ 0 → l'.sid = l.sid ∧ l'.keys = l.keys ∧ l'.runs = l.runs ∧ l'.apart = l.apart ∧ l'.rid = l.rid)
    (h3 : l.n = 0 → l'.rid = some (ridOf l'.task r)) (h4 : l.n ≠ 1 → l'.ditherSalt = l.ditherSalt)
    (h5 : ¬ (l.n + 1 = 23 ∧ l.task matches .keygen _) → l'.wide = l.wide)
    (f : face L = face { l' with runBelow := if σ₆.1.1.s.runs.length < σ₇.1.1.s.runs.length then .inr σ₆.1.1.s.runs.length else l'.runBelow })
    (e₁ : ∀ L, s₂.links.set c L = s.links.set c L) : Lat { s₂ with links := s₂.links.set c L } σ₇ := by
  have e := e₁ L
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  have ml := List.mem_of_getElem? m
  have R := (i.2 l ml).2
  have t₆ : Lat s σ₆ := lat_congr t al.2
  have mu₆ := al.2; simp only [mu, Prod.mk.injEq] at mu₆
  have go := d.1.2
  rcases hb : l.runBelow with e₀ | e₀ <;> rw [hb] at R a4 <;> rw [a4] at go <;> simp only [Sum.elim_inl, Sum.elim_inr] at R go
  swap
  · obtain ⟨a, -, -, -, -, -, ⟨pa, -⟩, -⟩ := R
    have three : 3 ≤ passAt l.task := by cases l.task <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
    obtain ⟨b1, b2, b3, b4, b5⟩ := h2 (by omega)
    have w := h5 fun u => by
      rcases ht : l.task with ρ | _ | _ <;> rw [ht] at u pa <;> simp [passAt] at u pa
      omega
    have e₇ : mu σ₇ = mu σ₆ := by unfold mu; rw [d.2]; simp only [Watch.note, a4, Sum.elim_inr]
    refine lat_congr (lat_face t₆ m e (f.trans ?_)) e₇
    simp only [face, next_len go, lt_irrefl, if_false, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, w, h4 (by omega), hb]
  obtain ⟨rfl, -, R⟩ := R
  obtain ⟨a, -, W, -, n0, -, -, salt, sec, wn, wl⟩ := R o
  have at0 : l.attempts = 0 := W.2.2.2.1
  obtain ⟨named, dd, v, go⟩ := go
  have run := reply_goes go
  rw [← mu₆.2.1] at salt sec; rw [← mu₆.2.2] at wl
  have fs : σ₇.2.firsts = if l.n = 0 then (l.first, ridOf l'.task r, l') :: σ₆.2.firsts else σ₆.2.firsts := by
    rw [d.2]; simp only [Watch.note, a4, Sum.elim_inl, a6]; split_ifs <;> first | rfl | omega
  have ss : σ₇.2.seconds = if l.n = 1 then (l.first, l') :: σ₆.2.seconds else σ₆.2.seconds := by
    rw [d.2]; simp only [Watch.note, a4, Sum.elim_inl, a6]; split_ifs <;> first | rfl | omega
  have ws : σ₇.2.wides = l'.wide.toList.map (l.first, ·, goesOn σ₆.1.1 l.first r p) ++ σ₆.2.wides := by
    rw [d.2]; simp only [Watch.note, a4, Sum.elim_inl, a6]; split_ifs <;> rfl
  have salt' : l'.ditherSalt = (σ₇.2.seconds.lookup l.first).elim [] (·.ditherSalt) := by
    rw [ss]; split_ifs with u
    · rw [List.lookup_cons_self]; rfl
    · rw [h4 u, salt]
  have wide' : σ₇.2.wides.lookup l.first = l'.wide.map (·, goesOn σ₆.1.1 l.first r p) := by
    rw [ws]; rcases l'.wide with _ | x
    exacts [wl, List.lookup_cons_self]
  have tail {y : ℕ × SessionId G × Link G} (q : y.1 = l.first) (u : l'.rid = some y.2.1 ∧ y.2.1.1 = y.2.2.task ∧ l'.party = y.2.2.party ∧ l'.sid = y.2.2.sid ∧
      l'.keys = y.2.2.keys ∧ l'.runs = y.2.2.runs ∧ l'.seeds = y.2.2.seeds ∧ l'.apart = y.2.2.apart) : σ₇.2.Later y L := by
    refine later_face ?_ f
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := u
    refine ⟨a1.trans q.symm, u1, u2, u3, u4, u5, u6, u7, u8, q ▸ salt', ?_, fun w hw => ?_⟩
    · rw [q, wide']; show l'.wide = _; cases l'.wide <;> rfl
    · rw [q, wide'] at hw
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hw
      show (if _ then _ else l'.runBelow) = _
      rw [a4]; exact run
  have fL : L.first = l'.first ∧ L.rid = l'.rid ∧ L.attempts = l'.attempts := ⟨congrArg (·.1) f, congrArg (·.2.1) f, congrArg (·.2.2.2.2.2.2.2.2.2.2.2) f⟩
  refine lat_update t₆ m at0 (fL.2.2.trans (a5.trans at0)) (fL.1.trans a1) (fun y my => ?_) (fun y my => ?_) (fun e' n => ⟨?_, ?_⟩)
    (fun y my q => ?_) (fun u => ?_) e
  · rw [fs]; split_ifs; exacts [List.mem_cons_of_mem _ my, my]
  · rw [fs] at my; split_ifs at my
    exacts [(List.mem_cons.1 my).symm.imp_right fun u => by rw [u], .inl my]
  · rw [ss]; split_ifs; exacts [lookup_off n .., rfl]
  · rw [ws]; rcases l'.wide with _ | x
    exacts [rfl, lookup_off n ..]
  · rw [fs] at my; split_ifs at my with u
    · rcases List.mem_cons.1 my with rfl | my
      · exact tail rfl ⟨h3 u, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have := (i.1.firsts.1 y (mu₆.1 ▸ my)).2.1 l ml q.symm u
        rw [o] at this; cases this
    · obtain ⟨-, u1, u2, u3, u4, u5, u6, u7, u8, -⟩ := mine t₆ m at0 my q
      obtain ⟨b1, b2, b3, b4, b5⟩ := h2 u
      exact tail q ⟨b5.trans u1, u2, a2.trans u3, b1.trans u4, b2.trans u5, b3.trans u6, a3.trans u7, b4.trans u8⟩
  · rw [fs]; split_ifs with n
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨y, my, h⟩ := t₆.2.1 l ml at0 ((h2 n).2.2.2.2 ▸ fL.2.1 ▸ u)
      exact ⟨y, my, h.1.symm⟩
theorem wk_own {β : Type} {f : Unit → W G β} {x : Cut G} (t : Lat s σ) (h : ∀ σ₁, Alike σ σ₁ → Wk k g (f ()) s σ₁) :
    Wk k g (match x.listed l.party with
      | some y => l.entry l.last y.1 >>= fun e => need' (y.2 = e) >>= f
      | _ => f ()) s σ := by
  split
  exacts [wk_hush (hush_entry _ _ _) t fun _ σ₁ a _ => wk_need (lat_congr t a.2) fun _ => h σ₁ a, h σ ⟨rfl, rfl⟩]
theorem lat_mu (e : mu σ' = mu σ) (t : Lat s σ) : Lat s σ' := lat_congr t e
theorem wk_maybe {β : Type} {q : Prop} [Decidable q] {u : Wires G → Wires G} {f : Unit → W G β} (hu : ∀ s, (u s).links = s.links)
    (h : ∀ s', s'.links = s.links → Wk k g (f ()) s' σ) : Wk k g (if q then modify u >>= f else f ()) s σ := by
  split_ifs
  exacts [wk_modify (h _ (hu s)), h s rfl]
set_option maxHeartbeats 800000 in
theorem wk_reply (i : Inv k g s σ) (t : Lat s σ) (m : s.links[c]? = some l) (common private') : Wk k g (l.reply k c common private') s σ := by
  unfold Link.reply
  refine wk_get (wk_need t fun o => wk_modify ?_)
  have t₀ : Lat { s with links := s.links.set c { l with isOpen := false } } σ := lat_face t m rfl rfl
  have e₀ : ∀ L, ({ s with links := s.links.set c { l with isOpen := false } } : Wires G).links.set c L = s.links.set c L := fun _ => List.set_set ..
  generalize ({ s with links := s.links.set c { l with isOpen := false } } : Wires G) = s₁ at t₀ e₀ ⊢
  split
  swap; · exact wk_fail t₀
  rename_i x _
  refine wk_own t₀ fun σ₁ a₁ => ?_
  focus
    have lat {σ' : Mach G} (a : Alike σ σ') : Lat s₁ σ' := lat_congr t₀ a.2
    refine wk_hush (hush_spoiled l x) (lat a₁) fun bad σ₂ a _ => ?_
    have a₂ := a₁.trans a
    refine wk_join (P := fun sid => l.n ≠ 0 → sid = l.sid) (hush_ite (fun u => (hush_hash _ _).mono fun _ _ n => (n u).elim) fun _ => hush_with fun _ => rfl)
      (lat a₂) fun sid σ₃ a hs => ?_
    have a₃ := a₂.trans a
    refine wk_hush (hush_hash _ _) (lat a₃) fun dg σ₄ a _ => ?_
    have a₄ := a₃.trans a
    refine wk_join (P := fun l₂ => ∃ keys runs apart, l₂ = { l with sid := sid, n := l.n + 1, digest := dg, keys := keys, runs := runs, apart := apart } ∧
      (l.n ≠ 0 → keys = l.keys ∧ runs = l.runs ∧ apart = l.apart)) (hush_ite (fun u => (hush_keyed _ x s).mono fun _ ⟨a, b, c, e⟩ =>
        ⟨a, b, c, e, fun n => (n (Nat.succ.inj u)).elim⟩) fun _ => hush_with ⟨_, _, _, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩) (lat a₄) ?_
    rintro _ σ₅ a ⟨keys, runs, apart, rfl, hk⟩
    have a₅ := a₄.trans a
    refine wk_join (hush_ite (fun _ => hush_down) fun _ => hush_pure) (lat a₅) fun au σ₆ a _ => ?_
    have a₆ := a₅.trans a
    refine wk_join (P := fun w => ¬ (l.n + 1 = 23 ∧ l.task matches .keygen _) → w = l.wide)
      (hush_ite (fun u => (hush_bind hush_down fun _ => hush_map hush_down).mono fun _ _ n => (n u).elim) fun _ => hush_with fun _ => rfl)
      (lat a₆) fun wide σ₇ a hw => ?_
    have a₇ := a₆.trans a
    refine wk_down fun before σ₈ d₈ => wk_down fun said σ₉ d₉ => wk_down fun now σ' d' => ?_
    have a₈ : Alike σ σ₈ := a₇.trans ⟨does_core d₈ trivial, does_mu d₈⟩
    have b₁ : before.1.length = σ₈.1.1.s.runs.length := by rw [d₈.1.2, does_core d₈ trivial]; exact List.length_map ..
    have b₂ : now.1.length = σ₉.1.1.s.runs.length := by rw [d'.1.2]; exact List.length_map ..
    refine wk_maybe (fun _ => rfl) fun s₂ e => wk_put _ fun b op => lat_mu (does_mu d') ?_
    refine lat_after i t m o a₈ d₉ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun n => ⟨hs n, (hk n).1, (hk n).2.1, (hk n).2.2, if_neg fun u => n (Nat.succ.inj u)⟩) (fun n => if_pos (congrArg (· + 1) n))
      (fun n => if_neg fun u => n (Nat.succ.inj u)) hw ?_ (fun L => e ▸ e₀ L)
    rw [← b₁, ← b₂]
    by_cases q : before.1.length < now.1.length ∧ l.task.slots ≠ 0
    · simp only [face, if_pos q]
    · simp only [face, if_neg q]
end Late
open Late
theorem lat_init (pk : Party G → Bytes) (z) : Lat { pk := pk } (z, ({} : Watch G)) := ⟨nofun, nofun, fun _ _ _ _ => nofun⟩
/-- Each move but a fall keeps Lat. -/
theorem lat_walk (i : Inv k g s σ) (t : Lat s σ) (x : ByteMove G) (nf : ∀ h, x ≠ .fall h) :
    Walks k g (fun y σ' => Lat y.2 σ') (Wires.answer k x s) σ := by
  cases x with
  | ora z => exact fun _ _ d => lat_congr t (does_mu d)
  | fn f =>
    cases f with
    | g w y =>
      refine walks_bind fun z σ' d => ?_
      have t' : Lat s σ' := lat_congr t (does_mu d)
      split_ifs
      exacts [fun _ _ d => lat_congr t' (does_mu d nofun), t']
    | hash y => exact fun _ _ d => lat_congr t (does_mu d)
    | prf key w y => exact fun _ _ d => lat_congr t (does_mu d)
  | committee ρ data =>
    exact wk_get (wk_hush (hush_hash _ _) t fun _ σ' a _ => wk_need (lat_congr t a.2) fun _ => wk_set (wk_end hush_pure (lat_congr t a.2)))
  | outside h ct y a b lo hi =>
    refine wk_get (wk_hush (P := fun _ => True) ?_ t fun _ σ' a _ => wk_need (lat_congr t a.2) fun _ => wk_set (wk_end hush_down (lat_congr t a.2)))
    cases y <;> exact hush_hash _ _
  | start j data => exact wk_start i t j data
  | reply c common private' =>
    refine wk_get ?_
    rcases m : s.links[c]? with _ | l
    exacts [wk_fail t, wk_reply i t m _ _]
  | abort c => exact wk_abort t c
  | sign c data => exact wk_sign t c data
  | hedge y n => exact wk_end (hush_bind hush_down fun _ => hush_pure) t
  | refused c o =>
    refine wk_get ?_
    rcases s.links[c]? with _ | l
    exacts [wk_fail t, wk_need t fun _ => wk_end (hush_map (hush_mapM (fun _ => by exact hush_down) _)) t]
  | fall h => exact (nf h rfl).elim
/-- The same, joined to a run that keeps another claim. -/
theorem lat_step (i : Inv k g s σ) (t : Lat s σ) (x : ByteMove G) (nf : ∀ h, x ≠ .fall h) {P} (h : Runs k g P (Wires.answer k x s) σ) :
    Runs k g (fun y σ' => P y σ' ∧ Lat y.2 σ') (Wires.answer k x s) σ := h.walks (lat_walk i t x nf)
end MoulinMajority.Adaptive.OnBytes.Linking.Keep
