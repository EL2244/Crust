import MoulinHelped.Adaptive.OnBytes.Proof.LinkLaterWalk
/-! # Each move but a fall keeps the links of the first replies -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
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
theorem later_off {μ μ' : Watch G} {y} (h : μ.Later y l) (a : μ'.seconds.lookup y.1 = μ.seconds.lookup y.1) (b : μ'.wides.lookup y.1 = μ.wides.lookup y.1)
    (c : μ'.seals.find? (·.first = y.1) = μ.seals.find? (·.first = y.1)) : μ'.Later y l := by unfold Watch.Later at *; rwa [a, b, c]
/-- A link before signing moves on, and the watch changes at its run alone. -/
theorem lat_update {s' : Wires G} (t : Lat s σ) (m : s.links[c]? = some l) (a : l.attempts = 0) (a' : L.attempts = 0) (f : L.first = l.first)
    (sub : σ.2.firsts ⊆ σ'.2.firsts) (new : ∀ y ∈ σ'.2.firsts, y ∈ σ.2.firsts ∨ y.1 = l.first)
    (off : ∀ e ≠ l.first, σ'.2.seconds.lookup e = σ.2.seconds.lookup e ∧ σ'.2.wides.lookup e = σ.2.wides.lookup e ∧
      σ'.2.seals.find? (·.first = e) = σ.2.seals.find? (·.first = e))
    (here : ∀ y ∈ σ'.2.firsts, y.1 = l.first → σ'.2.Later y L) (some' : L.rid.isSome → ∃ y ∈ σ'.2.firsts, y.1 = l.first)
    (e : s'.links = s.links.set c L) (rd : s'.rounds = σ'.2.pads.map (·.1))
    (sl : ∀ l'' ∈ σ'.2.seals, ∀ x ∈ s.links.set c L, x.attempts = 0 → x.first = l''.first → 19 ≤ x.n) : Lat s' σ' := by
  unfold Lat; rw [e]
  refine ⟨rd, sl, fun y my => ?_, fun l' ml a₁ r => ?_, fun n n' l₁ l₂ u v a₁ a₂ w => ?_⟩
  · by_cases q : y.1 = l.first
    · exact ⟨L, self_set m, a', here y my q⟩
    obtain ⟨l', ml, a₁, h⟩ := t.2.2.1 y ((new y my).resolve_right q)
    obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    refine ⟨l', mem_set u fun d => q ?_, a₁, later_off h (off _ q).1 (off _ q).2.1 (off _ q).2.2⟩
    subst d; obtain rfl := Option.some.inj (u.symm.trans m); exact h.1.symm
  · obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    rcases get_set m u with ⟨-, rfl⟩ | ⟨d, u⟩
    · obtain ⟨y, my, q⟩ := some' r; exact ⟨y, my, here y my q⟩
    · obtain ⟨y, my, h⟩ := t.2.2.2.1 l' (List.mem_of_getElem? u) a₁ r
      have q : y.1 ≠ l.first := fun q => d (t.2.2.2.2 _ _ _ _ u m a₁ a (h.1.trans q))
      exact ⟨y, sub my, later_off h (off _ q).1 (off _ q).2.1 (off _ q).2.2⟩
  · rcases get_set m u with ⟨rfl, rfl⟩ | ⟨-, u'⟩ <;> rcases get_set m v with ⟨e', rfl⟩ | ⟨-, v'⟩
    exacts [e'.symm, t.2.2.2.2 _ _ _ _ m v' a a₂ (f.symm.trans w), e' ▸ t.2.2.2.2 _ _ _ _ u' m a₁ a (w.trans f), t.2.2.2.2 _ _ _ _ u' v' a₁ a₂ w]
theorem seal_set (t : Lat s σ) (m : s.links[c]? = some l) (f : L.first = l.first) (a : L.attempts = l.attempts) (ln : l.n ≤ L.n) :
    ∀ l'' ∈ σ.2.seals, ∀ x ∈ s.links.set c L, x.attempts = 0 → x.first = l''.first → 19 ≤ x.n := by
  intro l'' ml x mx ax fx
  obtain ⟨n, u⟩ := List.getElem?_of_mem mx
  rcases get_set m u with ⟨-, rfl⟩ | ⟨-, u⟩
  · exact (t.2.1 l'' ml l (List.mem_of_getElem? m) (a ▸ ax) (f ▸ fx)).trans ln
  · exact t.2.1 l'' ml x (List.mem_of_getElem? u) ax fx
/-- The fields that Later reads. -/
def face (l : Link G) := (l.first, l.rid, l.party, l.sid, l.keys, l.runs, l.seeds, l.apart, l.ditherSalt, l.wide, l.runBelow, l.ctx, l.attempts)
theorem later_face {μ : Watch G} {y} (h : μ.Later y l) (e : face L = face l) : μ.Later y L := by
  simp only [face, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -⟩ := e
  unfold Watch.Later at *; rwa [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
theorem mine (t : Lat s σ) (m : s.links[c]? = some l) (a : l.attempts = 0) {y} (my : y ∈ σ.2.firsts) (q : y.1 = l.first) : σ.2.Later y l := by
  obtain ⟨l', ml, a₁, h⟩ := t.2.2.1 y my
  obtain ⟨n, u⟩ := List.getElem?_of_mem ml
  obtain rfl := t.2.2.2.2 _ _ _ _ u m a₁ a (h.1.trans q)
  obtain rfl := Option.some.inj (u.symm.trans m); exact h
theorem lat_signing {s' : Wires G} (t : Lat s σ) (m : s.links[c]? = some l) (a : l.attempts ≠ 0) (a' : L.attempts ≠ 0) (e : s'.links = s.links.set c L)
    (rd : s'.rounds = s.rounds) : Lat s' σ := by
  unfold Lat; rw [e, rd]
  refine ⟨t.1, fun l'' ml x mx ax fx => ?_, fun y my => ?_, fun l' ml a₁ r => ?_, fun n n' l₁ l₂ u v a₁ a₂ w => ?_⟩
  · obtain ⟨n, u⟩ := List.getElem?_of_mem mx
    rcases get_set m u with ⟨-, rfl⟩ | ⟨-, u⟩
    exacts [(a' ax).elim, t.2.1 l'' ml x (List.mem_of_getElem? u) ax fx]
  · obtain ⟨l', ml, a₁, h⟩ := t.2.2.1 y my
    obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    refine ⟨l', mem_set u fun d => a ?_, a₁, h⟩
    subst d; obtain rfl := Option.some.inj (u.symm.trans m); exact a₁
  · obtain ⟨n, u⟩ := List.getElem?_of_mem ml
    rcases get_set m u with ⟨-, rfl⟩ | ⟨d, u⟩
    exacts [(a' a₁).elim, t.2.2.2.1 l' (List.mem_of_getElem? u) a₁ r]
  · rcases get_set m u with ⟨rfl, rfl⟩ | ⟨-, u'⟩ <;> rcases get_set m v with ⟨e', rfl⟩ | ⟨-, v'⟩
    exacts [e'.symm, (a' a₁).elim, (a' a₂).elim, t.2.2.2.2 _ _ _ _ u' v' a₁ a₂ w]
theorem lat_face {s' : Wires G} (t : Lat s σ) (m : s.links[c]? = some l) (e : s'.links = s.links.set c L) (f : face L = face l)
    (rd : s'.rounds = s.rounds := by rfl) (ln : l.n ≤ L.n := by exact Nat.le_refl _) : Lat s' σ := by
  have a' : L.attempts = l.attempts := congrArg (·.2.2.2.2.2.2.2.2.2.2.2.2) f
  by_cases a : l.attempts = 0
  · refine lat_update t m a (a'.trans a) (congrArg (·.1) f) (fun _ m => m) (fun _ m => .inl m) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun y my q => later_face (mine t m a my q) f) (fun r => ?_) e (rd.trans t.1) (seal_set t m (congrArg (·.1) f) a' ln)
    obtain ⟨y, my, h⟩ := t.2.2.2.1 l (List.mem_of_getElem? m) a ((congrArg (·.2.1) f : L.rid = l.rid) ▸ r)
    exact ⟨y, my, h.1.symm⟩
  · exact lat_signing t m a (a' ▸ a) e rd
theorem lat_append {s' : Wires G} (t : Lat s σ)
    (n : L.attempts = 0 → L.rid = none ∧ (∀ l ∈ s.links, l.attempts = 0 → l.first ≠ L.first) ∧ ∀ l'' ∈ σ.2.seals, l''.first ≠ L.first)
    (e : s'.links = s.links ++ [L]) (rd : s'.rounds = σ.2.pads.map (·.1)) : Lat s' σ := by
  unfold Lat; rw [e]
  have get {i l'} (u : (s.links ++ [L])[i]? = some l') : s.links[i]? = some l' ∨ i = s.links.length ∧ l' = L := by
    rcases lt_or_ge i s.links.length with h | h
    · exact .inl (by rwa [List.getElem?_append_left h] at u)
    · rw [List.getElem?_append_right h, List.getElem?_singleton] at u; split_ifs at u with w
      exact .inr ⟨by omega, (Option.some.inj u).symm⟩
  refine ⟨rd, fun l'' ml x mx ax fx => ?_, fun y my => (t.2.2.1 y my).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩, fun l' ml a₁ r => ?_, fun i i' l₁ l₂ u v a₁ a₂ w => ?_⟩
  · rcases List.mem_append.1 mx with mx | mx
    · exact t.2.1 l'' ml x mx ax fx
    · obtain rfl := List.mem_singleton.1 mx; exact ((n ax).2.2 l'' ml fx.symm).elim
  · rcases List.mem_append.1 ml with ml | ml
    · exact t.2.2.2.1 l' ml a₁ r
    · obtain rfl := List.mem_singleton.1 ml; rw [(n a₁).1] at r; cases r
  · rcases get u with u' | ⟨rfl, rfl⟩ <;> rcases get v with v' | ⟨e', e''⟩
    · exact t.2.2.2.2 _ _ _ _ u' v' a₁ a₂ w
    · subst e''; exact ((n a₂).2.1 _ (List.mem_of_getElem? u') a₁ w).elim
    · exact ((n a₁).2.1 _ (List.mem_of_getElem? v') a₂ w.symm).elim
    · exact e'.symm
theorem wk_put_last {y} {s' : Wires G} (t : Lat s σ)
    (n : L.attempts = 0 → L.rid = none ∧ (∀ l ∈ s.links, l.attempts = 0 → l.first ≠ L.first) ∧ ∀ l'' ∈ σ.2.seals, l''.first ≠ L.first)
    (hl : s'.links = s.links ++ [L]) (rd : s'.rounds = σ.2.pads.map (·.1)) : Wk k g (L.put s.links.length y) s' σ :=
  wk_put L fun b op => lat_face (c := s.links.length) (l := L) (lat_append (s' := s') t n hl rd) (by simp [hl]) rfl rfl
theorem wk_put_last' {y} {R : List (Link G)} (t : Lat { s with rounds := R } σ)
    (n : L.attempts = 0 → L.rid = none ∧ (∀ l ∈ s.links, l.attempts = 0 → l.first ≠ L.first) ∧ ∀ l'' ∈ σ.2.seals, l''.first ≠ L.first) :
    Wk k g (L.put s.links.length y) { s with links := s.links ++ [L], rounds := R } σ :=
  wk_put_last (s := { s with rounds := R }) t n rfl t.1

theorem wk_start (i : Inv k g s σ) (t : Lat s σ) (j data) : Wk k g (startRun k j data) s σ := by
  have old : ∀ l ∈ s.links, l.first < (wd σ).runs.length := fun l m => i.1.first_lt (o := stat (back l)) (List.mem_map_of_mem m)
  have sold : ∀ l'' ∈ σ.2.seals, l''.first < (wd σ).runs.length := fun l'' ml => by
    obtain ⟨y, my, e⟩ := i.1.sealed l'' ml
    obtain ⟨-, -, -, a, ha, -⟩ := i.1.firsts.1 y my
    rw [← e]; exact (List.getElem?_eq_some_iff.1 ha).1
  have rest {σ₁ : Mach G} (al : Alike σ σ₁) (version : Bytes) (parts : List Bytes) (tk : Task G) (keys : Party G → ℕ) : Wk k g (do
      need' (version = text "moulin-h-1")
      let c ← down .count
      let .sent b ← down (.start j tk) | failure
      let l : Link G := { party := j, task := tk, parts := parts, runBelow := .inl c, first := c, keys := keys }
      down (.sec (.source (k.host j)))
      let sent ← ((l.fields.filter (j ∈ ·.senders tk)).flatMap (·.targets tk j)).mapM fun i => do
        let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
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
    exact wk_put_last (lat_congr (s' := s) t₇ a₈.2) (fun _ => ⟨rfl, fun l m _ => ec ▸ (old l m).ne, fun l'' ml => by
      have mu8 : mu σ₈ = mu σ := a₈.2.trans (a₇.2.trans (a₆.2.trans (a₅.2.trans (a₄.2.trans ((does_mu d₃).trans ((does_mu d₂).trans al.2))))))
      have s8 : σ₈.2.seals = σ.2.seals := by have := congrArg (fun x => x.2.2.2.1) mu8; simpa only [mu] using this
      rw [ec]; exact (sold l'' (s8 ▸ ml)).ne⟩) rfl (lat_congr (s' := s) t₇ a₈.2).1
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
theorem lat_pads {s' : Wires G} {σ' : Mach G} (t : Lat s σ)
    (e : (σ'.2.firsts, σ'.2.seconds, σ'.2.wides, σ'.2.seals) = (σ.2.firsts, σ.2.seconds, σ.2.wides, σ.2.seals))
    (l : s'.links = s.links) (r : s'.rounds = σ'.2.pads.map (·.1)) : Lat s' σ' := by
  simp only [Prod.mk.injEq] at e
  unfold Lat Watch.Later at *
  rw [l, e.1, e.2.1, e.2.2.1, e.2.2.2]; exact ⟨r, t.2⟩
theorem note_fast {σ' : Mach G} {L : Link G} {e ts msg y} (d : Does k g (.fastSign L e ts msg) σ y σ') :
    (σ'.2.firsts, σ'.2.seconds, σ'.2.wides, σ'.2.seals) = (σ.2.firsts, σ.2.seconds, σ.2.wides, σ.2.seals) ∧
    σ'.2.pads = (if (y matches .sent _) ∧ L.party ∈ L.task.signers then ((nextDg σ.1.1 e { request := (ts, msg), fast := true }).map (L, ·)).toList
      else []) ++ σ.2.pads := by
  rw [d.2]; refine ⟨rfl, ?_⟩
  rcases y with _ | b | _ | _ <;> by_cases h : L.party ∈ L.task.signers <;> simp [Watch.note, shortOf, sentOf, h, Option.filter]
theorem wk_sign (i : Inv k g s σ) (t : Lat s σ) (c data) : Wk k g (act k (.sign c data)) s σ := by
  refine wk_get ?_
  rcases m : s.links[c]? with _ | l
  · exact wk_fail t
  dsimp only
  split
  swap; · exact wk_fail t
  rename_i sid ts msg kind e h
  have ha : l.runBelow = .inr e := (Prod.mk.inj h).2
  refine wk_need t fun hn => wk_hush (hush_soft trivial) t fun seen σ₁ a₁ _ => wk_hush (hush_hash _ _) (lat_congr t a₁.2) fun dg σ₂ a₂ _ => ?_
  have a₁₂ := a₁.trans a₂
  have t₂ : Lat s σ₂ := lat_congr t a₁₂.2
  have run : ∃ a, σ₂.1.1.s.runs[e]? = some a := by
    have := (i.2 l (List.mem_of_getElem? m)).2; rw [ha] at this; obtain ⟨a, ma, -⟩ := this
    exact ⟨a, by rw [a₁₂.1]; exact ma⟩
  by_cases kd : kind = 1
  · rw [if_pos kd]
    refine wk_down fun y σ₃ d => ?_
    obtain ⟨e₃, p₃⟩ := note_fast d
    rcases y with _ | b | _ | _
    all_goals first
      | exact wk_fail (lat_pads t₂ e₃ rfl (by rw [p₃]; simpa using t₂.1))
      | skip
    refine wk_set ?_
    obtain ⟨a, ha'⟩ := run
    refine wk_put_last' (lat_pads t₂ e₃ rfl ?_) (fun u => ?_)
    · rw [p₃]; simp only [nextDg, ha', Option.map_some, kd, true_and]
      split_ifs <;> simp [t₂.1]
    · have := (Finset.mem_Icc.1 hn.2.2.2.2).1; simp only at u; omega
  · rw [if_neg kd]
    refine wk_down fun y σ₃ d => ?_
    have t₃ : Lat s σ₃ := lat_congr t₂ (does_mu d)
    rcases y with _ | b | _ | _
    all_goals first
      | exact wk_fail t₃
      | skip
    refine wk_set (wk_put_last (s := s) t₃ (fun u => absurd u (by have := (Finset.mem_Icc.1 hn.2.2.2.2).1; simp only; omega)) rfl ?_)
    simp only [kd, false_and, if_false]; exact t₃.1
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
end Late
open Late
theorem lat_init (pk : Party G → Bytes) (z) : Lat { pk := pk } (z, ({} : Watch G)) := ⟨rfl, nofun, nofun, nofun, fun _ _ _ _ => nofun⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
