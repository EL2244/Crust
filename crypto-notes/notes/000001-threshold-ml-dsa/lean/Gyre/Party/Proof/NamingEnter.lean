import Gyre.Party.Proof.NamingDefs
/-! # Naming: a member and the coordinator enter a node -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

/-- The node behind a lock. -/
def settle {S : Type} : Plan S → Plan S | .lock K => K | N => N
theorem tagOf_map {S S' : Type} (φ : S → S') (N : Plan S) : tagOf (N.map φ) = tagOf N := by cases N <;> rfl
theorem gives (hw : w.Fine) (hv : w.x.Valid w.O) {y : Member} {i : ℕ} (hI : w.Is c.batch i y) (ht : c.task = w.x) {r : Run} (hV : r.view = c.view)
    (coins v) (h : Verified w.O w.x w.me i (y.give w.O { w.me i with fresh := coins } r v)) :
    w.Gives c i (y.give w.O { w.me i with fresh := coins } r v) := by
  unfold Member.give at h ⊢
  generalize hp : (y.task.target.elim [] fun c => c.all.map fun j => _ : List Bytes) = ps at h ⊢
  have key : ps.length = c.newcomers ∧ ∀ p ∈ ps, p.length = kemBytes + packedLen 1280 := by
    rw [← hp, Lead.newcomers, ht, show y.task = w.x from hI.task]
    cases e : w.x.target with
    | none => exact ⟨rfl, nofun⟩
    | some t =>
      refine ⟨by simp [Committee.all, upTo], fun p hp => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      obtain ⟨ct, s, e1, e2⟩ := hw.whole.wraps _ (w.O.linkCoins y.link (w.O.digest 9 (t.linkKey j))) ((hv.2.2.1 t e).1.2.2.2.2.2.2.2 j hj).2.2.1
        (hw.whole.short.1 ..)
      simp [linkTo, e1, e2, pack_length]
  obtain ⟨k1, k2⟩ := key
  have dl (p) (_ : p ∈ ps) : (w.O.digest 23 p).length = 64 := hw.whole.long.1 ..
  have l1 := length_flatMap_const _ _ _ dl
  have l2 : ps.flatten.length = (kemBytes + packedLen 1280) * ps.length := by
    simpa using length_flatMap_const id _ ps k2
  dsimp only at h ⊢
  generalize hσ : Identity.sign w.O _ _ _ = σ at h ⊢
  have l3 : σ.length = sigBytes := hσ ▸ hw.whole.signature ..
  unfold World.Gives
  dsimp only
  rw [← k1]
  have c1 := cut_mid [8] (ps.flatMap (w.O.digest 23)) (σ ++ ps.flatten) (i := 1) rfl l1.symm
  have c2 := cut_mid (8 :: ps.flatMap (w.O.digest 23)) σ ps.flatten (i := 1 + 64 * ps.length) (by simp [l1]; omega) l3.symm
  rw [← List.append_assoc] at c1
  refine ⟨rfl, by simp only [List.length_append, List.length_cons, l1, l2, l3]; ring, ?_, fun j hj => ?_⟩
  · rw [show cut (8 :: ps.flatMap (w.O.digest 23) ++ σ ++ ps.flatten) 1 _ = _ from c1, c2, ht, ← hV, ← show y.batch = c.batch from hI.batch, ← show y.task = w.x from hI.task, ← hσ]
    have := h coins "gyre/given" _ (8 :: ps.flatMap (w.O.digest 23)) (hw.whole.long.1 ..) (by decide)
      (.inr (.inr (.inl ⟨rfl, by rw [List.length_cons, l1, k1, Lead.newcomers, ht, Nat.add_comm]⟩))) (by rw [hσ]; exact ⟨ps.flatten, rfl⟩)
    rwa [← show y.task = w.x from hI.task] at this
  · have a1 := cut_flatMap id _ ps k2 (8 :: ps.flatMap (w.O.digest 23) ++ σ) [] j hj
    have a2 := cut_flatMap _ _ ps dl [8] (σ ++ ps.flatten) j hj
    simp only [List.flatMap_id, List.append_nil, List.length_append, List.length_cons, l1, l3, id, List.length_nil] at a1 a2
    rw [show 1 + 64 * ps.length + sigBytes + j * (kemBytes + packedLen 1280) = 64 * ps.length + 1 + sigBytes + (kemBytes + packedLen 1280) * j by ring,
      a1, ← a2, ← List.append_assoc]
    rfl
/-- A member enters the node that the coordinator has entered. -/
theorem entered (hw : w.Fine) (hv : w.x.Valid w.O) {y : Member} {i : ℕ} {r : Run} {N : Plan Two} (hI : w.Is c.batch i y) (ht : c.task = w.x)
    (hm : c.mode = .running) (nd : c.members.Nodup) (hi : i ∈ c.members) (h1 : r.members = c.members) (h2 : r.got.length = c.members.length)
    (h3 : r.vote = .none) (hN : tagOf N ∉ [0, 1] ∧ ∀ K, N = .lock K → tagOf K ∈ [2, 6, 8]) (hV : r.view = c.view)
    (hl : c.locked = (r.locked || tagOf N = 5)) (hs : c.shown = shownOn N r.locked r.shown) (coins req) :
    let z := y.enter w.O w.E w.Ends (some { w.me i with fresh := coins }) req r (N.map (pt i))
    w.At c (settle N) i (bare z.2) ∧ (Verified w.O w.x w.me i z.1 → w.Good c (settle N) i z.1) ∧
      ∀ s ∈ z.2.stored, s ∈ y.stored ∨ (Verified w.O w.x w.me i s.2 → w.Certifies c (settle N) i s.2) := by
  have at' {z : Member} {r' : Run} {Q} (hz : w.Is c.batch i (bare z)) (e : z.phase = .running r') (a : r'.members = r.members) (b : r'.got = r.got)
      (v : r'.vote = r.vote) (s : w.Sync c Q i r') : w.At c Q i (bare z) := by
    unfold World.At; rw [hm]; exact ⟨hz, .inr ⟨r', e, a.trans h1, b ▸ h2, v.trans h3, .inl s⟩⟩
  have ek : y.task.kind = w.x.kind := by rw [show y.task = w.x from hI.task]
  have tags {r' : Run} (a : r'.members = r.members) (b : r'.got = r.got) (kind) : c.Tags (y.echo w.O r' kind).1 :=
    echo_tags hw.whole.toSound nd (by rw [show y.me = i from hI.me]; exact hi) (a.trans h1) (b ▸ h2) kind
  unfold World.Good
  rw [hm]
  cases N with
  | sum => exact absurd (by simp [tagOf]) hN.1
  | coin => exact absurd (by simp [tagOf]) hN.1
  | lock K =>
    have := hN.2 K rfl
    have hl' : c.locked = true := by simpa [tagOf] using hl
    cases K <;> simp [tagOf] at this
    all_goals exact ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext hV rfl, hl'.symm, hs.symm⟩, fun _ => ⟨nofun, by first | exact .inl (tags rfl rfl _) | trivial⟩, fun _ => .inl⟩
  | echo k => exact ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext hV rfl, by simpa [tagOf] using hl.symm, hs.symm⟩, fun _ => ⟨nofun, .inl (tags rfl rfl _)⟩, fun _ => .inl⟩
  | ask k => exact ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext hV rfl, by simpa [tagOf] using hl.symm, hs.symm⟩, fun _ => ⟨nofun, trivial⟩, fun _ => .inl⟩
  | stop => exact ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext hV rfl, by simpa [tagOf] using hl.symm, hs.symm⟩,
      fun _ => ⟨by dsimp only [Plan.map, Member.enter]; split <;> nofun, trivial⟩, fun _ => .inl⟩
  | «show» v note k =>
    refine ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext hV rfl, by simpa [tagOf] using hl.symm, hs.symm⟩, fun _ => ⟨nofun, _, rfl, ?_⟩, fun _ => .inl⟩
    rw [← h1]
    exact length_vouch hw.whole.toSound (h1 ▸ nd) (by rw [show y.me = i from hI.me]; exact h1 ▸ hi) (h1 ▸ h2) _ _
  | tell v k =>
    have hl : r.locked = c.locked := by simpa [tagOf] using hl.symm
    dsimp only [Plan.map, Member.enter, settle]
    rw [ht, ek]
    by_cases q : w.x.kind = .reshare
    · rw [if_pos q, if_pos q]
      exact ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext (hV.trans (if_pos q).symm) rfl, hl, hs.symm⟩,
        fun h => ⟨nofun, gives hw hv hI ht hV coins _ h⟩, fun _ => .inl⟩
    · rw [if_neg q, if_neg q]
      exact ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext (by rw [← hV]; exact (if_neg q).symm) rfl, hl, hs.symm⟩, fun _ => ⟨nofun, rfl⟩, fun _ => .inl⟩
  | store rho t s1 =>
    refine ⟨at' { hI with } rfl rfl rfl rfl ⟨Prod.ext hV rfl, by simpa [tagOf] using hl.symm, hs.symm⟩, fun _ => ⟨nofun, .inl rfl⟩,
      fun s hs => ?_⟩
    dsimp only [Plan.map, Member.enter] at hs
    split at hs
    swap; · exact .inl hs
    cases hs
    refine .inr fun hv => ⟨hm, rho, t, s1, rfl, rfl, ?_⟩
    rw [ht, ← hV, ← show y.batch = c.batch from hI.batch]
    have := hv coins "gyre/certificate" _ [7] (hw.whole.long.1 ..) (by decide) (.inl rfl) ⟨[], List.append_nil _⟩
    rwa [show y.task = w.x from hI.task] at this ⊢
theorem lead_enter (N : Plan Two) (h0 : d.locked = false → d.shown = 0) : ∃ set, d.enter w.H w.E (N.map Prod.snd) =
    { d with plan := (settle N).map Prod.snd, locked := d.locked || tagOf N = 5, shown := shownOn N d.locked d.shown, set } := by
  cases N
  case «show» v note k =>
    refine ⟨(d.enter w.H w.E ((Plan.show v note k).map Prod.snd)).set, ?_⟩
    dsimp only [Plan.map, Lead.enter, shownOn, settle]
    by_cases a : d.locked = true
    · by_cases b : note = [] <;> simp [tagOf, a, b]
    · simp [tagOf, a, h0 (by simpa using a)]
  all_goals exact ⟨d.set, by simp [Plan.map, Lead.enter, shownOn, settle, tagOf]⟩
theorem msg_send (common : Bytes) (own : List Bytes) (m : Mode) (i : ℕ) :
    msg (d.send common own m).2 d.log.length i = common ++ own.getD (d.members.idxOf i) [] ∧
      (∀ k < d.log.length, msg (d.send common own m).2 k i = msg d k i) ∧ (d.send common own m).2.log.length = d.log.length + 1 ∧
      (d.send common own m).2.log.getLast? = some ⟨common, own, d.batch.listed.map fun _ => none⟩ :=
  ⟨by simp [msg, Lead.send], fun k hk => by simp [msg, Lead.send, List.getElem?_append_left hk], by simp [Lead.send], by simp [Lead.send]⟩
/-- A member at a running node waits for answers, or stands at the node, or has stopped. -/
theorem World.At.running {i : ℕ} {y : Member} (h : w.At d M i (bare y)) (hm : d.mode = .running) : w.Is d.batch i y ∧
    ((∃ a b c e f, y.phase = .objected a b c e f) ∨ ∃ r, y.phase = .running r ∧ r.members = d.members ∧ r.got.length = d.members.length ∧
      r.vote = .none ∧ (w.Sync d M i r ∨ r.plan = .stop ∧ r.locked = false)) := by
  unfold World.At at h
  rw [hm] at h
  exact ⟨{ h.1 with }, h.2.imp (fun ⟨_, _, a, b, c, e, f, h, _⟩ => ⟨a, b, c, e, f, h⟩) id⟩
/-- The senders of signatures, each with its signature. -/
theorem proofs_signed {r : Run} (pre : Bytes) {g : List (ℕ × Bytes)} (hg : Among (g.map (·.1)) r.members) (hr : ∀ j ∈ r.members, 1 ≤ j ∧ j ≤ 128)
    (h0 : g ≠ []) (hl : ∀ a ∈ g, a.2.length = sigBytes) :
    Member.proofs r (pre ++ (putParties (g.map (·.1)) ++ g.flatMap (·.2))) pre.length = some g := by
  have few : (g.map (·.1)).length ≤ 128 := by
    simpa [upTo] using (hg.nodup.subperm fun j hj => (mem_upTo.2 (hr j (hg.2 j hj)) : j ∈ upTo 128)).length_le
  have hp := parties_putParties pre (g.flatMap (·.2)) (within := r.members) (by omega) hg.1 fun j hj => by
    have := hr j (hg.2 j hj); exact ⟨by omega, by omega, hg.2 j hj⟩
  have pos := List.length_pos_iff.2 h0
  have len : (pre ++ putParties (g.map (·.1)) ++ g.flatMap (·.2)).length = pre.length + 1 + (1 + sigBytes) * g.length := by
    rw [List.length_append, List.length_append, length_putParties, length_flatMap_const _ _ _ hl, List.length_map]; ring
  rw [← List.append_assoc]
  simp only [Member.proofs, hp, Option.bind_eq_bind, Option.bind_some, List.find?_cons, len, List.length_map, decide_true]
  rw [decide_eq_false (by simp only [sigBytes]; omega)]
  refine congrArg some (List.ext_getElem (by simp) fun k k1 k2 => ?_)
  have := cut_flatMap (·.2) _ g hl (pre ++ putParties (g.map (·.1))) [] k k2
  rw [List.append_nil, List.length_append, length_putParties, List.length_map, ← Nat.add_assoc] at this
  simp only [List.getElem_mapIdx, List.getElem_map, this]
theorem count_signed {y : Member} {g : List (ℕ × Bytes)} (nd : (g.map (·.1)).Nodup) (Y : ℕ → Bytes)
    (h : ∀ a ∈ g, a.2.length = sigBytes ∧ y.task.who.signed w.O a.1 "gyre/statement" (Y a.1) a.2) :
    g.length ≤ 1 + g.countP fun a => decide (y.Vouched w.O a.1 a.2 (Y a.1)) := by
  have := filter_ne_le nd y.me
  rw [List.filter_map, List.length_map, List.length_map, ← List.countP_eq_length_filter] at this
  have : g.countP _ ≤ g.countP fun a => decide (y.Vouched w.O a.1 a.2 (Y a.1)) :=
    List.countP_mono_left (p := (fun j => decide (j ≠ y.me)) ∘ (·.1)) fun a ha e => decide_eq_true ⟨by simpa using e, by
      rw [if_neg (by rw [(h a ha).1]; decide)]; exact (h a ha).2⟩
  omega
end Gyre.Party.Naming
