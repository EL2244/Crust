import Gyre.Party.Proof.HonestTagsBase
/-! # An honest batch: echoes and robust openings -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {K : Cast}

/-- The coordinator decodes the shares that go to it alone. -/
theorem decoded_all (hK : K.Fine O) (hd : Keeps dec) {d : Lead} (hc : K.Calm d) {v : List Two} (low : ∀ a ∈ v, a.1.natDegree ≤ K.B.f)
    (hv : v.length ≤ 2 ^ 24) (kind : Fin 256) (tail : ℕ → Bytes) (n : ℕ) (ht : ∀ i ∈ K.L, (tail i).length = n) :
    let g := K.L.map fun i => (i, v.map (pt i))
    d.decoded dec (K.L.map fun i => (i, kind :: pack (v.map (pt i)) ++ tail i)) kind.val v.length n = some (g, d) ∧
      d.value g v.length = v.map (pt 0) := by
  intro g
  have one (i) (hi : i ∈ K.L) : Lead.vector kind.val v.length n (i, kind :: pack (v.map (pt i)) ++ tail i) = some (i, v.map (pt i)) := by
    have := unpack_pack [kind] (tail i) (v.map (pt i))
    simp only [List.length_map, List.length_singleton, List.cons_append, List.nil_append] at this
    simp [Lead.vector, byte_val, pack_length, ht i hi, this]; omega
  have e : (K.L.map fun i => (i, kind :: pack (v.map (pt i)) ++ tail i) : Answers).filterMap (Lead.vector kind.val v.length n) = g := by
    rw [List.filterMap_map, List.filterMap_congr (g := some ∘ fun i => (i, v.map (pt i))), List.filterMap_eq_map]
    exact one
  have fo : d.formed (K.L.map fun i => (i, kind :: pack (v.map (pt i)) ++ tail i)) kind.val v.length n = d := by
    rw [Lead.formed, List.filter_eq_nil_iff.2 fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; rw [one i hi]; simp]
    rfl
  have few := hK.many
  have keep : dec d.batch.f v.length g = some g := hd _ _ _ (by simpa [g, Function.comp_def] using hK.rise)
    (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha; exact ⟨by have := hK.range i hi; dsimp only; omega, by simp⟩)
    (by have := hK.few; rw [hc.batch]; omega) (by omega)
    (by simp [g, hc.batch]; omega) ⟨fun c => (v.getD c 0).1, fun c hc' => ⟨by
      beta_reduce; rw [List.getD_eq_getElem _ _ hc', hc.batch]; exact low _ (List.getElem_mem hc'), fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact getD_pt ..⟩⟩
  refine ⟨?_, ?_⟩
  · simp only [Lead.decoded, e, fo, keep, Option.map_some]
    rw [List.filter_eq_nil_iff.2 fun x hx => by simpa [g] using hx]
    rfl
  · have len : (K.L.take (K.B.f + 1)).length = K.B.f + 1 := by rw [List.length_take]; omega
    have sub := hK.small (List.take_sublist (K.B.f + 1) K.L)
    have := through_pt (points_of_le (sub.2.1.imp ne_of_lt) fun a ha => (sub.2.2 a ha).2.1) (v := v)
      (fun a ha => by have := low a ha; omega) 0
    rw [Lead.value, through_take, hc.batch, ← this]
    simp only [g, ← List.map_take, List.map_map, Function.comp_def, List.map_id', len]
theorem object_calm (d : Lead) {a : Answers} (h : ∀ x ∈ a, x.2.head? ≠ some 11) : d.object O a = d := by
  unfold Lead.object
  rw [List.filter_eq_nil_iff.2 fun x hx => by simpa using h x hx]
  split_ifs <;> rfl
theorem dispatch_echo (hK : K.Fine O) {d : Lead} (hc : K.Calm d) (hm : d.mode = .running) {k : Plan Fq} (hp : d.plan = .echo k) (Y : Bytes) :
    ∃ w, dispatch H E O Ends dec assemble d (K.L.map fun i => (i, 4 :: K.tags O i Y)) =
      (({ d with vouched := w, view := O.view d.view 5 [] } : Lead).enter H E k).send [byte 5]
        (K.L.map (K.relayed O fun _ => Y)) .running := by
  generalize ha : (K.L.map fun i => (i, 4 :: K.tags O i Y) : Answers) = a
  have ob : d.object O a = d := object_calm d fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 (ha ▸ hx); simp
  have n3 : ¬ ∃ x ∈ a, x.2 = [3] := fun ⟨x, hx, e⟩ => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 (ha ▸ hx); simp at e
  have tags (x) (hx : x ∈ a) : d.Tags x.2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (ha ▸ hx)
    simp [Lead.Tags, length_tags hK hi, hc.members, add_comm]
  have all : a.filter (fun x => d.Tags x.2) = a := List.filter_eq_self.2 fun x hx => decide_eq_true (tags x hx)
  have nil : d.name ((a.filter fun x => ¬ d.Tags x.2).map (·.1)) = d := by
    rw [List.filter_eq_nil_iff.2 fun x hx => by simpa using tags x hx]; rfl
  have own : d.members.map (d.tagsFor a 1) = K.L.map (K.relayed O fun _ => Y) := by
    rw [hc.members]
    exact List.map_congr_left fun l hl => ha ▸ tagsFor_all hK hc.members (fun _ => [4]) (fun _ => Y) 1 (fun _ _ => rfl) hl
  have many : ¬ a.length < d.task.who.T := by rw [← ha, List.length_map, hc.task]; exact not_lt.2 hK.many.2
  have e : dispatch H E O Ends dec assemble d a =
      d.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running := by
    unfold dispatch
    rw [hm, hp]
    simp only [ob, Lead.Objected, hc.objections, many, n3, and_false, if_false, ne_eq, not_true_eq_false]
  rw [e]
  simp only [Lead.relay, all, nil, many, if_false, own]
  exact ⟨_, rfl⟩
/-- Entering an opening changes the node, the count and the set alone. -/
theorem enter_show (c : Lead) (v : List Fq) (note) (k : List Fq → Plan Fq) (h0 : c.locked = false → c.shown = 0) :
    c.enter H E (.show v note k) =
      { c with plan := .show v note k, shown := shownOn (.show v note k) c.locked c.shown, set := (c.enter H E (.show v note k)).set } := by
  by_cases a : ¬ c.locked = true
  · simp only [Lead.enter, shownOn, if_pos a]; rw [← h0 (by simpa using a)]
  · by_cases b : note = []
    · simp only [Lead.enter, shownOn, if_neg a, if_pos b]
    · simp only [Lead.enter, shownOn, if_neg a, if_neg b]
theorem opening_all (hK : K.Fine O) (hd : Keeps dec) {d : Lead} (hc : K.Calm d) {v : List Two} (low : ∀ a ∈ v, a.1.natDegree ≤ K.B.f)
    (hv : v.length ≤ 2 ^ 24) (V : Bytes) (kind : ℕ) : ∃ w,
    d.opening O dec (K.L.map fun i => (i, 5 :: pack (v.map (pt i)) ++ K.tags O i (K.stmt O V kind (O.digest 19 (pack (v.map (pt i)))))))
      v.length = some (v.map (pt 0), K.L.map (K.opener O V kind v), { d with view := O.view d.view 6 (pack (v.map (pt 0))), vouched := w }) := by
  obtain ⟨e1, e2⟩ := decoded_all hK hd hc low hv 5 (fun i => K.tags O i (K.stmt O V kind (O.digest 19 (pack (v.map (pt i))))))
    (32 * (d.members.length - 1)) fun i hi => by rw [length_tags hK hi, hc.members]
  generalize ha : (K.L.map fun i => (i, 5 :: pack (v.map (pt i)) ++ K.tags O i (K.stmt O V kind (O.digest 19 (pack (v.map (pt i)))))) :
    Answers) = a at e1 ⊢
  have kept : a.filter (·.1 ∈ (K.L.map fun i => (i, v.map (pt i))).map (·.1)) = a := List.filter_eq_self.2 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (ha ▸ hx); simpa using hi
  have e1' : d.decoded dec a 5 v.length (32 * (d.members.length - 1)) = some (K.L.map fun i => (i, v.map (pt i)), d) := e1
  simp only [Lead.opening, e1', Option.map_some, kept, e2]
  refine ⟨_, congrArg some (Prod.ext rfl (Prod.ext ?_ rfl))⟩
  show d.members.map _ = _
  rw [hc.members]
  refine List.map_congr_left fun l hl => ?_
  rw [← ha, tagsFor_all hK hc.members (fun j => 5 :: pack (v.map (pt j))) _ _ (fun _ _ => by simp [pack_length, add_comm]) hl, hc.batch]
  simp only [Cast.opener, ← List.map_take, List.filter_map, List.map_map, List.flatMap_map, Function.comp_def, List.map_id']
  congr 2
  refine List.flatMap_congr fun j _ => ?_
  simp only [cut, List.cons_append, List.drop_one, List.tail_cons]
  exact List.take_left' (by simp [pack_length])
theorem dispatch_show {d : Lead} (hm : d.mode = .running) {v : List Fq} {note k} (hp : d.plan = .show v note k) {a : Answers} {o own d'}
    (e : d.opening O dec a v.length = some (o, own, d')) :
    dispatch H E O Ends dec assemble d a = afterOpening H E d d' own o (k o) := by
  have : dispatch H E O Ends dec assemble d a = d.shares O H E dec v k a := by
    unfold dispatch
    rw [hm, hp]
  rw [this]
  simp only [Lead.shares, e]
  rfl
/-- The part of a member in a message. -/
def entry' (L : List ℕ) (own : List Bytes) (i : ℕ) : Bytes := own.getD (L.idxOf i) []
theorem entry'_map {L : List ℕ} (g : ℕ → Bytes) {a : ℕ} (ha : a ∈ L) : entry' L (L.map g) a = g a := by
  have := List.idxOf_lt_length_iff.2 ha
  rw [entry', List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_idxOf]
theorem handle_echo {y : Member} {id : Identity} {i : ℕ} {V : Bytes} {k : Plan Fq} {locked : Bool} {shown : ℕ} {b : Bytes}
    (hp : y.phase = .running (K.run O i V (.echo k) locked shown))
    (q : y.Quorum O (K.run O i V (.echo k) locked shown) (if locked then 3 else 1) b) :
    y.handle O H E Ends (some id) 5 b = .ok (y.enter O E Ends (some id) ⟨[], []⟩ (K.run O i (O.view V 5 []) (.echo k) locked shown) k) := by
  simp only [Member.handle, hp]
  cases locked <;> simp [Member.run, Cast.run, Member.echoKind] at q ⊢ <;> simp [q] <;> rfl
/-- All members vouch, and all move on to an opening. -/
theorem echo_step (hK : K.Fine O) {c : Lead} {xs : ℕ → Member} {V : Bytes} {u : List Two} {note} {g : List Fq → Plan Two} {locked shown ap}
    (h : K.Ready O H E Ends c xs V (.echo (.show u note g)) locked shown ap) (hl : c.log.length < 2 ^ 20) (hsh : shownOn (.show u note g) locked shown ≤ 3)
    (h0 : locked = false → shown = 0) :
    ∃ c' xs', round O H E Ends dec assemble K.me c xs = (.next, c', xs') ∧
      K.Ready O H E Ends c' xs' (O.view V 5 []) (.show u note g) locked (shownOn (.show u note g) locked shown) ap ∧
      c'.log.length = c.log.length + 1 ∧ c'.set = (c.enter H E ((Plan.show u note g).map Prod.snd)).set ∧ c'.tried = c.tried := by
  have : Nonempty Member := ⟨xs 0⟩
  choose! rep y hs he using h.arrive
  have hrep : ∀ i ∈ K.L, (y i).stored.elim (rep i) (·.2) = 4 :: K.tags O i (K.stmt O V (if locked then 3 else 1) (zeros 64)) :=
    fun i hi => by rw [(he i hi).2.stored]; exact (he i hi).1
  obtain ⟨d, ys, hd, hy, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h.calm (by have := h.long; omega) h.thin h.clean (by simp [h.mode])
    (by simp [h.plan, Plan.map]) rep y hs fun i hi => ⟨4, _, hrep i hi, plain (by decide), by rw [length_tags hK hi]; have := hK.few; omega⟩
  have ea : (K.L.map fun i => (i, (y i).stored.elim (rep i) (·.2)) : Answers) =
      K.L.map fun i => (i, 4 :: K.tags O i (K.stmt O V (if locked then 3 else 1) (zeros 64))) :=
    List.map_congr_left fun i hi => by rw [hrep i hi]
  have same : d.mode = c.mode ∧ d.plan = c.plan ∧ d.view = c.view ∧ d.locked = c.locked ∧ d.shown = c.shown ∧ d.set = c.set ∧
      d.tried = c.tried := by rw [hd.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := same
  obtain ⟨w, ed⟩ := dispatch_echo (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble) hK hd.calm (s1.trans h.mode)
    (s2.trans h.plan) (K.stmt O V (if locked then 3 else 1) (zeros 64))
  rw [ea] at e
  simp only [ed] at e
  generalize hX : (({ d with vouched := w, view := O.view d.view 5 [] } : Lead).enter H E ((Plan.show u note g).map Prod.snd)) = X at e
  have set : X.set = (c.enter H E ((Plan.show u note g).map Prod.snd)).set := by
    rw [← hX]; simp only [Plan.map, Lead.enter, s4, s6, hd.calm.task, h.calm.task]; split_ifs <;> rfl
  generalize hn : shownOn (.show u note g) locked shown = sh
  have eX : X = { d with vouched := w, view := O.view V 5 [], plan := (Plan.show u note g).map Prod.snd, shown := sh, set := X.set } := by
    rw [← hn]
    rw [← hX]
    refine (enter_show { d with vouched := w, view := O.view d.view 5 [] } _ _ _ fun x => s5.trans (h.count.trans (h0 (h.lock.symm.trans (s4.symm.trans x))))).trans ?_
    simp only [s3, s4, s5, h.view, h.lock, h.count]
    rfl
  subst hn
  have calm : K.Calm X := by
    have q := hd.calm
    rw [eX]; exact ⟨q.task, q.batch, q.members, q.side, q.objections, q.lied, q.silent, q.away, q.behind, q.seen⟩
  have caught : K.Caught X := by rw [eX]; exact hd.caught
  have len : X.log.length = c.log.length := by rw [eX]; exact hd.len
  have len' : (X.send [byte 5] (K.L.map (K.relayed O fun _ => K.stmt O V (if locked then 3 else 1) (zeros 64))) .running).2.log.length =
      c.log.length + 1 := by simp [Lead.send, len]
  refine ⟨_, ys, e, ⟨⟨calm.task, calm.batch, calm.members, calm.side, calm.objections, calm.lied, calm.silent, calm.away, calm.behind,
    calm.seen⟩, rfl, ?_, ?_, ?_, ?_, by have := h.long; omega, Thin.send (by rw [eX]; exact hd.thin h.thin) _ (by simp) (by simpa using hK.few) (fun b hb => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb
      have := (List.length_filter_le (· ≠ l) K.L).trans hK.few; rw [length_relayed hK]; omega),
    fun i hi => hy i hi ▸ (he i hi).2.stored, fun _ _ x => (nomatch x), fun i hi => ?_⟩, len', set, ?_⟩
  · show X.view = _; rw [eX]
  · show X.plan = _; rw [eX]
  · show X.locked = _; rw [eX]; exact s4.trans h.lock
  · show X.shown = _; rw [eX]
  · have at' := (he i hi).2
    rw [delivery_send calm caught _ _ _ hi, len', len, hy i hi, ← at'.seen]
    refine step_one (kind := byte 5) (by rw [at'.seen]; omega) ?_ fun calls => ?_
    · show (entry' _ _ _).length < _
      rw [entry'_map _ hi, length_relayed hK]
      have := (List.length_filter_le (· ≠ i) K.L).trans hK.few; omega
    · have is : K.Is O i { y i with calls, last := true } := ⟨at'.task, at'.me, at'.link, at'.seed, at'.batch, at'.hedge⟩
      have q := quorum_all hK hi is V ((Plan.echo (.show u note g)).map (pt i)) locked shown (if locked then 3 else 1)
        (by split_ifs <;> omega)
      refine ⟨_, _, ?_, entered hK is at'.approved at'.stored rfl (id := { K.me i with fresh := O.hedge (y i).hedge calls }) (O.view V 5 []) ((Plan.echo (.show u note g)).map (pt i))
        ((Plan.show u note g).map (pt i)) locked shown hsh ⟨[], []⟩ (fun _ _ x => nomatch x) (by simp [Plan.map])
        (fun _ _ _ x => nomatch x)⟩
      show Member.handle O H E Ends _ _ 5 (entry' _ _ _) = _
      rw [entry'_map _ hi]
      exact handle_echo at'.phase q
  · show X.tried = _; rw [eX]; exact s7
/-- The coordinator decodes the clear values, and each member opens them from its part of the next message. -/
theorem show_step (hK : K.Fine O) (hd : Keeps dec) {c : Lead} {xs : ℕ → Member} {V : Bytes} {v : List Two} {note} {k : List Fq → Plan Two}
    {locked shown ap} (h : K.Ready O H E Ends c xs V (.show v note k) locked shown ap) (low : ∀ a ∈ v, a.1.natDegree ≤ K.B.f)
    (hv : v.length ≤ 2 ^ 24) (hsh : shown ≤ 3) :
    let o := v.map (pt 0)
    ∃ d own ys, (let e := afterOpening H E c d own o ((k o).map Prod.snd); round O H E Ends dec assemble K.me c xs = (e.1, e.2, ys)) ∧
      K.Calm d ∧ K.Caught d ∧ d.mode = .running ∧ d.view = O.view V 6 (pack o) ∧ d.locked = locked ∧ d.shown = shown ∧ d.set = c.set ∧
      d.tried = c.tried ∧ d.log.length = c.log.length ∧ (Thin d ∧ own.length ≤ 128 ∧ ∀ b ∈ own, b.length ≤ 2 ^ 32) ∧ ∀ i ∈ K.L, let P := (Plan.show v note k).map (pt i)
        K.At O i V P locked shown c.log.length ap (ys i) ∧ (own.getD (K.L.idxOf i) []).length < 2 ^ 32 - 1 ∧ ∀ y, K.Is O i y →
          y.opened O (K.run O i V P locked shown) (if locked then 3 + shown else 2) (v.map (pt i)) (own.getD (K.L.idxOf i) []) = some o := by
  intro o
  have : Nonempty Member := ⟨xs 0⟩
  choose! rep y hs he using h.arrive
  generalize hk : (if locked then 3 + shown else 2) = kind
  have k7 : kind ≠ 7 := by rw [← hk]; split_ifs <;> omega
  have hrep : ∀ i ∈ K.L, (y i).stored.elim (rep i) (·.2) =
      5 :: pack (v.map (pt i)) ++ K.tags O i (K.stmt O V kind (O.digest 19 (pack (v.map (pt i))))) :=
    fun i hi => by rw [(he i hi).2.stored, ← hk]; exact (he i hi).1
  obtain ⟨d, ys, hd', hy, e⟩ := round_calm (dec := dec) (assemble := assemble) hK h.calm (by have := h.long; omega) h.thin h.clean (by simp [h.mode])
    (by simp [h.plan, Plan.map]) rep y hs fun i hi => ⟨5, _, hrep i hi, plain (by decide), by
      have := hK.few; show (pack _ ++ _).length < _; rw [List.length_append, length_tags hK hi, pack_length, List.length_map, packedLen]; omega⟩
  have ea : (K.L.map fun i => (i, (y i).stored.elim (rep i) (·.2)) : Answers) = _ := List.map_congr_left fun i hi => by rw [hrep i hi]
  have same : d.mode = c.mode ∧ d.plan = c.plan ∧ d.view = c.view ∧ d.locked = c.locked ∧ d.shown = c.shown ∧ d.set = c.set ∧
      d.tried = c.tried := by rw [hd'.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := same
  obtain ⟨w, eo⟩ := opening_all hK hd hd'.calm low hv V kind
  rw [ea] at e
  have q := hd'.calm
  refine ⟨{ d with view := O.view d.view 6 (pack o), vouched := w }, K.L.map (K.opener O V kind v), ys, ?_,
    ⟨q.task, q.batch, q.members, q.side, q.objections, q.lied, q.silent, q.away, q.behind, q.seen⟩, hd'.caught, s1.trans h.mode,
    by rw [← h.view, ← s3], s4.trans h.lock, s5.trans h.count, s6, s7, hd'.len, ⟨hd'.thin h.thin, by simpa using hK.few, fun b hb => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hb; have := length_opener hK V kind hv l; omega⟩, fun i hi => ⟨hy i hi ▸ (he i hi).2, ?_, fun z hz => ?_⟩⟩
  · rw [dispatch_show (s1.trans h.mode) (s2.trans h.plan) (by rw [List.length_map]; exact eo)] at e
    have : ∀ d' own P, afterOpening H E d d' own o P = afterOpening H E c d' own o P := fun d' own P => by
      simp only [afterOpening, s4, s5, q.task, h.calm.task]
    rw [← this]; exact e
  · show (entry' _ _ _).length < _
    rw [entry'_map _ hi]; exact length_opener hK V kind hv i
  · show z.opened O _ _ _ (entry' _ _ _) = _
    rw [entry'_map _ hi]; exact opened_all hK hi hz V _ locked shown kind k7 low
end Gyre.Party
