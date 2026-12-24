import Shamir.Protocol.Basic
/-! The offsets that draw γ afresh change nothing before γ is revealed. -/
namespace Faest.Shamir.Cert
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat}

def NotGamma (it : Item) : Prop := ∀ q k, it ≠ .gamma q k

/-- A certification starts at step b. -/
structure At (path : List (Op n)) (b : Nat) (q : Tag) (s : Nat) (mo : Weights) (fresh : Items) : Prop where
  draw : ∃ (extra : Items) (u : Supply n), (∀ e ∈ extra, NotGamma e.1) ∧ opAt path b = .draw (extra ++ (.pad q :: (range s).map (Item.gamma q)).map (·, .big)) u
  cmp : opAt path (b + 1) = .compare
  gam : opAt path (b + 2) = .gamma q s
  cert : opAt path (b + 3) = .certify q s mo fresh
  fresh : ∀ e ∈ fresh, NotGamma e.1

def val (v : Nat → K) : Item → K | .gamma _ k => v k | _ => 0

theorem val_not {v it} (h : NotGamma it) : val v it = 0 := by
  cases it <;> first | rfl | exact absurd rfl (h _ _)

def theta (path : List (Op n)) (b : Nat) (lead : Fin n) (v : Nat → K) : Offsets n :=
  ⟨fun r t i => if r = b ∧ i = lead then (opAt path b).draws[t]?.elim 0 (val v ·.1) else 0, fun _ _ _ => 0, fun _ _ => false⟩

theorem found {l : Items} {it e} (h : l.zipIdx.find? (·.1.1 = it) = some e) : l[e.2]? = some e.1 ∧ e.1.1 = it :=
  ⟨List.mk_mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

variable {path : List (Op n)} {b s : Nat} {q : Tag} {mo : Weights} {fresh : Items} {lead : Fin n} {v : Nat → K}

theorem sum_theta (r t) : sum ((theta path b lead v).o r t) = if r = b then (opAt path b).draws[t]?.elim 0 (val v ·.1) else 0 := by
  rw [sum_single lead fun i h => by simp [theta, h]]; simp [theta]

theorem hid_early (r) (h : r ≤ b) (it) : (theta path b lead v).hid path r it = 0 ∧ (theta path b lead v).hidPlus path r it = fun _ => 0 := by
  induction r generalizing it with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    have ih := ih (by omega)
    have ne : r ≠ b := by omega
    have d : ((opAt path r).draws.zipIdx.find? (·.1.1 = it)).elim ((theta path b lead v).hid path r it)
        (fun e => sum ((theta path b lead v).o r e.2)) = 0 := by
      cases (opAt path r).draws.zipIdx.find? (·.1.1 = it) with
      | none => exact (ih it).1
      | some e => simp [sum_theta, ne]
    constructor
    · unfold Offsets.hid
      simp only [d]
      split
      · exact (ih _).1
      · simp [theta, GF.ofBool]
      · simp [(ih _).1]
      · rfl
    · unfold Offsets.hidPlus
      split
      · exact (ih _).2
      cases (opAt path r).draws.zipIdx.find? (·.1.1 = it) with
      | none => exact (ih it).2
      | some e => funext i; simp [theta, ne]

theorem hid_after (a : At path b q s mo fresh) (it) :
    (NotGamma it → (theta path b lead v).hid path (b + 1) it = 0) ∧
    ∀ k, k < s → (theta path b lead v).hid path (b + 1) (.gamma q k) = v k := by
  obtain ⟨extra, u, hx, e⟩ := a.draw
  have d (it) : (theta path b lead v).hid path (b + 1) it =
      ((opAt path b).draws.zipIdx.find? (·.1.1 = it)).elim 0 fun _ => val v it := by
    unfold Offsets.hid
    have : ((opAt path b).draws.zipIdx.find? (·.1.1 = it)).elim ((theta path b lead v).hid path b it)
        (fun e => sum ((theta path b lead v).o b e.2)) = ((opAt path b).draws.zipIdx.find? (·.1.1 = it)).elim 0 fun _ => val v it := by
      cases x : (opAt path b).draws.zipIdx.find? (·.1.1 = it) with
      | none => exact (hid_early b (Nat.le_refl _) it).1
      | some y => simp [sum_theta, (found x).1, (found x).2]
    simp only [this]
    rw [e]
  refine ⟨fun h => ?_, fun k hk => ?_⟩
  · rw [d, val_not h]; cases (opAt path b).draws.zipIdx.find? (·.1.1 = it) <;> rfl
  · rw [d]
    cases x : (opAt path b).draws.zipIdx.find? (·.1.1 = .gamma q k) with
    | some y => rfl
    | none =>
      have m : (Item.gamma q k, Subfield.big) ∈ (opAt path b).draws := by simp [e, Op.draws, hk]
      obtain ⟨t, ht⟩ := List.getElem?_of_mem m
      have := List.find?_eq_none.1 x (_, t) (List.mk_mem_zipIdx_iff_getElem?.2 ht)
      simp at this

theorem fits {G : Committee n} {F : Full G} {P} (a : At F.path b q s mo fresh) (hl : F.H lead = true) : (theta F.path b lead v).Fits F P := by
  obtain ⟨extra, u, hx, e⟩ := a.draw
  refine ⟨fun r t i => ?_, fun r t i => ?_, fun r t => sum_zero, fun _ _ h => nomatch h⟩
  · by_cases c : r = b ∧ i = lead
    · obtain ⟨rfl, rfl⟩ := c
      simp only [theta, hl, and_self, ite_true, Full.op]
      cases x : (opAt F.path r).draws[t]? with
      | none => rfl
      | some y =>
        have m := List.mem_of_getElem? x
        simp only [e, Op.draws, List.mem_append, List.mem_map] at m
        rcases m with m | ⟨it, _, rfl⟩
        · simp [val_not (hx y m)]
        · simp
    · simp only [theta, c, ite_false]
      split
      · cases (F.op r).draws[t]? <;> simp
      · rfl
  · simp only [theta]
    split
    · cases (F.op r).products[t]? <;> simp
    · rfl

section
variable {G : Committee n} {F E : Full G} {C P D}

theorem share_eq {r i} (h : r ≤ b) (t : TwinAt F E (theta E.path b lead v) r i) : (F.state r i).share = (E.state r i).share :=
  funext fun it => funext fun p => by rw [t.share, (hid_early r h it).1]; simp
theorem plus_eq {r i} (h : r ≤ b) (t : TwinAt F E (theta E.path b lead v) r i) : (F.state r i).plus = (E.state r i).plus :=
  funext fun it => by rw [t.plus, (hid_early r h it).2]; simp

theorem idx {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (hp : p ∈ ps) : ps[(ps.map (·.name)).idxOf p.name]? = some p := by
  induction ps with
  | nil => cases hp
  | cons x ps ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    by_cases e : x.name = p.name
    · rcases List.mem_cons.1 hp with rfl | h
      · simp
      · exact absurd (e ▸ List.mem_map_of_mem h) nd.1
    · have h := (List.mem_cons.1 hp).resolve_left fun h => e (h ▸ rfl)
      simp [List.idxOf_cons, beq_false_of_ne e, ih nd.2 h]

def Spreads : Op n → Prop | .toss .. | .verify .. | .opening .. => True | _ => False

theorem spreads_ops (S : Settings n) (inputs before i) {o} (h : .spread o ∈ S.ops inputs before i) : Spreads o := by
  have rv {b : Bool} {x : Op n} (h : Op.spread o ∈ reveal b x) (hx : Spreads x) : Spreads o := by
    unfold reveal at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · cases h; exact hx
      · subst h; exact hx.elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; exact hx.elim
  have ce {m fr ex} : Op.spread o ∉ S.certify before m fr ex := by simp [Settings.certify]
  have ce' {fr : Items} : Op.spread o ∉ (if fr.isEmpty then [] else S.certify before 0 fr []) := by split; simp; exact ce
  cases i with
  | check =>
    simp only [Settings.ops, List.mem_append, List.mem_flatMap, List.mem_cons, Settings.stage] at h
    rcases h with ⟨m, -, h | h | h⟩ | h | h
    · split at h
      · exact absurd h ce
      · split at h
        · cases h
        · exact absurd h ce
    · cases h
    · split at h
      · exact rv h trivial
      · simp at h
    · cases h
    · exact rv h trivial
  | opening x =>
    rcases List.mem_append.1 h with h | h
    · exact absurd h ce'
    · exact rv h trivial
  | give x =>
    rcases List.mem_append.1 h with h | h
    · exact absurd h ce'
    · simp at h
  | _ => simp [Settings.ops] at h

theorem spreads (g : E.Good C P D) {r o} (e : E.op r = .spread o) : Spreads o := by
  have m : Op.spread o ∈ E.path := by
    by_cases l : r < E.path.length
    · rw [← e]; simp [Full.op, opAt, l]
    · simp [Full.op, opAt, List.getElem?_eq_none (Nat.le_of_not_lt l)] at e
  rw [g.path, Choice.path, Settings.path] at m
  have (before rest) (h : Op.spread o ∈ C.settings.opsFrom P.inputs before rest) : Spreads o := by
    induction rest generalizing before with
    | nil => cases h
    | cons i rest ih => exact (List.mem_append.1 h).elim (spreads_ops _ _ _ _) (ih _)
  rcases List.mem_cons.1 m with h | h
  · cases h
  · exact this _ _ h

theorem get_congr {m m' : Me G} (i : m.i = m'.i) (s : m.share = m'.share) (p : m.pub = m'.pub) : m.get = m'.get := by
  funext l k; simp only [Me.get, i, s, p]
theorem memory_congr {m m' : Me G} (s : m.share = m'.share) (g : m.get = m'.get) : m.memory = m'.memory := by
  funext q ps k c; cases c <;> simp only [Me.memory, s, g]
theorem packed_congr {m m' : Me G} (i : m.i = m'.i) : m.packed = m'.packed := by
  funext xs g q; simp only [Me.packed, i]
theorem verify_congr {m m' : Me G} (i : m.i = m'.i) (a : m.memory = m'.memory) (t : m.tosses = m'.tosses) (q p ps j g k) :
    m.content (.verify q p ps false) j (.plane g k) = m'.content (.verify q p ps false) j (.plane g k) := by
  show m.packed (m.secrets j (.verify q p ps false)) g k = m'.packed (m'.secrets j (.verify q p ps false)) g k
  simp only [Me.secrets, a, t, packed_congr i]
theorem spread_congr {m m' : Me G} (i : m.i = m'.i) (a : m.memory = m'.memory) (t : m.tosses = m'.tosses) (q p ps pa j g k) :
    m.content (.spread (.verify q p ps pa)) j (.plane g k) = m'.content (.spread (.verify q p ps pa)) j (.plane g k) := by
  show (G.scheme.extend j k).eval (fun x => m.packed (m.secrets j (.verify q p ps pa)) _) =
    (G.scheme.extend j k).eval fun x => m'.packed (m'.secrets j (.verify q p ps pa)) _
  simp only [Me.secrets, a, t, packed_congr i]
theorem certify_congr {m m' : Me G} (s : m.share = m'.share) (t : m.gamma = m'.gamma) (q k mo fr j g p) :
    m.content (.certify q k mo fr) j (.plane g p) = m'.content (.certify q k mo fr) j (.plane g p) := by
  simp only [Me.content, s, t]
theorem word_congr {m m' : Me G} (s : m.share = m'.share) (g : m.get = m'.get) {op p}
    (z : p.masked = true → m.zero p.field ((op.products.map (·.name)).idxOf p.name) = m'.zero p.field ((op.products.map (·.name)).idxOf p.name))
    (a : p.masked = false → m.additiveShare op p.field (((ordinary op.products).map (·.name)).idxOf p.name) =
      m'.additiveShare op p.field (((ordinary op.products).map (·.name)).idxOf p.name)) : m.word op p = m'.word op p := by
  have od : m.operand = m'.operand := by funext p l k; simp only [Me.operand, g]
  cases h : p.masked
  · simp only [Me.word, od, h, a h, Bool.false_eq_true, ite_false]
  · simp only [Me.word, od, s, h, z h, ite_true]
theorem reshare_congr {m m' : Me G} (a : m.memory = m'.memory) (t : m.tosses = m'.tosses) (l : m.plus = m'.plus) (q p ps s slot) :
    m.reshareWord q p ps s slot = m'.reshareWord q p ps s slot := by
  simp only [Me.reshareWord, a, t, l]

theorem quiet_calm (ht : TwinStep) (g : E.Good C P D) (names : ∀ r, ((E.op r).products.map (·.name)).Nodup) (a : At E.path b q s mo fresh) (sh : Shifted F E (theta E.path b lead v)) (r) (h : r ≤ b + 1) :
    Quiet F E (theta E.path b lead v) r ∧ ∀ j, E.Honest j → Calm F E (theta E.path b lead v) r j := by
  induction r using Nat.strongRecOn with | _ r ih => ?_
  by_cases x : r = b + 1
  · subst x; simp only [Quiet, Calm, Full.op, a.cmp, Op.core, implies_true, and_self, or_true]
  by_cases y : r = b
  · subst y; obtain ⟨_, _, _, e⟩ := a.draw; simp only [Quiet, Calm, Full.op, e, Op.core, implies_true, and_self, or_true]
  have l : r ≤ b := by omega
  have tw := ht n G F E _ C P D g sh r fun s hs => (ih s hs (by omega)).1
  have st (i) (hi : E.Honest i) : (F.me r i).share = (E.me r i).share := share_eq l (tw i hi)
  have get (i) (hi : E.Honest i) : (F.me r i).get = (E.me r i).get := get_congr (m := F.me r i) (m' := E.me r i) rfl (st i hi) (tw i hi).pub
  have mem (i) (hi : E.Honest i) : (F.me r i).memory = (E.me r i).memory := memory_congr (st i hi) (get i hi)
  have ts (i) (hi : E.Honest i) : (F.me r i).tosses = (E.me r i).tosses := (tw i hi).tosses
  have op : F.op r = E.op r := by simp only [Full.op, sh.path]
  have msg (o : (E.op r).isOpening = false) (k : ∀ j to key, E.Honest j → key ∈ G.keys (E.op r) j to →
      (F.me r j).content (E.op r) to key = (E.me r j).content (E.op r) to key) (j) (hj : E.Honest j) (to) : F.message r j to = E.message r j to := by
    rw [Full.message_honest (F := F) (by simpa [Full.Honest, sh.corrupt] using hj) (Full.forces_of_not_opening (op ▸ o) _),
      Full.message_honest hj (Full.forces_of_not_opening o _), op]
    exact List.map_congr_left fun key hk => k j to key hj hk
  unfold Quiet Calm
  cases e : E.op r with
  | layer ps king via u =>
    refine ⟨fun i hi p hp => ?_, fun _ _ => .inr trivial⟩
    have o (t) : (theta E.path b lead v).o r t i = 0 := by simp [theta, y]
    have nd := names r
    rw [e] at nd
    replace nd : (ps.map (·.name)).Nodup := nd
    refine word_congr (st i hi) (get i hi) (fun m => ?_) fun m => ?_
    rotate_left
    · have hp' : p ∈ ordinary ps := List.mem_filter.2 ⟨hp, by simp [m]⟩
      have := sh.additive r i (((ordinary ps).map (·.name)).idxOf p.name) (.wire (.result p.name), p.field) hi (by
        rw [e, Op.draws, results, List.getElem?_map, idx (ps := ordinary ps) ((List.filter_sublist.map _).nodup nd) hp']; rfl)
      rw [o, K.add_zero, e] at this
      exact this
    · have := sh.zero r i ((ps.map (·.name)).idxOf p.name) p hi (by simp only [e, Op.products, idx nd hp]) m
      simp only [theta, K.add_zero] at this
      exact this
  | reshare q p ps s =>
    refine ⟨fun i hi slot _ => ?_, fun _ _ => .inr trivial⟩
    exact reshare_congr (mem i hi) (ts i hi) (plus_eq l (tw i hi)) ..
  | toss q p s => exact ⟨fun k _ => (hid_early r l _).1, fun _ _ => .inr trivial⟩
  | gamma q s => exact ⟨fun k _ => (hid_early r l _).1, fun _ _ => .inr trivial⟩
  | certify q s mo fr =>
    refine ⟨trivial, fun j hj => .inr (msg (by rw [e]; rfl) (fun j to key hj hk => ?_) j hj)⟩
    rw [e] at hk ⊢
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hk
    exact certify_congr (st j hj) (tw j hj).gamma ..
  | verify q p ps pa =>
    cases pa
    · refine ⟨trivial, fun j hj => .inr (msg (by rw [e]; rfl) (fun j to key hj hk => ?_) j hj)⟩
      rw [e] at hk ⊢
      obtain ⟨g, _, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hk
      exact verify_congr (m := F.me r j) (m' := E.me r j) rfl (mem j hj) (ts j hj) ..
    · exact ⟨trivial, fun _ _ => .inl rfl⟩
  | opening x _ => exact ⟨trivial, fun _ _ => .inr (.inr fun w => (hid_early r l _).1)⟩
  | give x _ => exact ⟨trivial, fun _ _ => .inr (.inr fun w => (hid_early r l _).1)⟩
  | spread o =>
    have sp := spreads g e
    cases o with
    | toss q p s => exact ⟨fun k _ => (hid_early r l _).1, fun _ _ => .inr trivial⟩
    | opening x _ => exact ⟨trivial, fun _ _ => .inr (.inr fun w => (hid_early r l _).1)⟩
    | verify q p ps pa =>
      refine ⟨trivial, fun j hj => .inr (msg (by rw [e]; rfl) (fun j to key hj hk => ?_) j hj)⟩
      rw [e] at hk ⊢
      obtain ⟨g, _, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hk
      exact spread_congr (m := F.me r j) (m' := E.me r j) rfl (mem j hj) (ts j hj) ..
    | _ => exact sp.elim
  | _ => exact ⟨trivial, fun _ _ => .inr trivial⟩
end

end Faest.Shamir.Cert
