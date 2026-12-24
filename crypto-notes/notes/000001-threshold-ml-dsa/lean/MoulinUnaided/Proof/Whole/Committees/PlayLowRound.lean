import MoulinUnaided.Proof.EngineWitness.EnterLoop
import MoulinUnaided.Proof.Whole.Channels.LateWitGate
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredGateLoop
import MoulinUnaided.Proof.Whole.Committees.PlayLowReply
open MoulinUnaided.Box MoulinUnaided.Engine.Witness.Enter MoulinUnaided.Whole.BaseLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew Ahead echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high walk_keyed walk_inside)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {X : Board k} {z : (W G).K.σ}
  {c : ℕ} {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

variable (g : Good k ρ₀ dr sl) (hh : ((task (G := G) ρ₀).old.sort (· ≤ ·)).head? = some h)
include g hh
theorem play_round {L giv r' g₀ ns n} (hn : ns = 0) (B : Rest K dr sl ρ₀ cs giv r y X) (lt : cs.length < 21)
    (hr : ∀ j ∈ (task (G := G) ρ₀).old, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt (task ρ₀) 14 j cs.length ∧ Enter.Deaf True m.echo k' ∧
      (cs = [] → Blind k') ∧ Enter.Hops (k' (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none ∧
      (cs.length + 1 = 21 ↔ (r' j).isLeft) ∧ (waits (r' j) = some .one ↔ cs = []))
    (hO : ∀ e ∈ echoAt (task ρ₀) 14 h cs.length, ∀ a, OG (a, e, 0) = ((sentOf (r h)).coin.getD (0, 0, 1, 0), g₀)) :
    ∃ b y' X', Plays K dr OK OG s z (flight (task ρ₀) L ns y n) X y' X' ∧ Rest K dr sl ρ₀ (b :: cs)
      (fun j => if cs.length = 1 then (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j).given else giv j) r' y' X' ∧
      ∀ e ds i σ, ds.length ≠ cs.length + 1 → At X.w e (task ρ₀, ds) i σ → At X'.w e (task ρ₀, ds) i σ := by
  subst hn
  have ho : h ∈ (task (G := G) ρ₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hb : ∀ j ∈ (task (G := G) ρ₀).old ∪ (task ρ₀).new, body (y j) = (sentOf (r j)).body := fun j hj => (B.all j (mem_all.1 hj)).2.body
  let b : Common (E G) := ⟨common (task ρ₀) L (body <| y ·), fun _ => .inr 0, (aux <| y ·), 0⟩
  obtain ⟨y', X', p, inv, q, -⟩ := play_roll (K := K) (dr := dr) (OK := OK) (OG := OG) (s := s) (z := z) (ρ₀ := ρ₀) (X := X)
    (fun c j => go (.reply c b 0 (held (task ρ₀) L (body <| y ·) j)) (passed y j))
    (fun c Y => Glob k ρ₀ K dr sl Y (read k ρ₀ cs b :: cs) ∧ (∀ c' ≥ c, ∀ j, (seatsOf ρ₀)[c']? = some j → Pos k ρ₀ sl Y cs (giv j) j (r j) c') ∧
      (∀ i ∈ (task (G := G) ρ₀).old, Mark k ρ₀ Y cs i (r i)) ∧ (cs ≠ [] → ∀ c (j : MoulinUnaided.Box.Party G), (seatsOf ρ₀)[c]? = some j → Y.u.rid c ≠ none) ∧
      ∀ e ds i σ, ds.length ≠ cs.length + 1 → At X.w e (task ρ₀, ds) i σ → At Y.w e (task ρ₀, ds) i σ)
    (fun c y' X => ∀ j, (seatsOf ρ₀)[c]? = some j → Pos k ρ₀ sl X (read k ρ₀ cs b :: cs)
      (if cs.length = 1 then (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j).given else giv j) j (r' j) c ∧
      Mark k ρ₀ X (read k ρ₀ cs b :: cs) j (r' j) ∧ Told k ρ₀ K dr sl (read k ρ₀ cs b :: cs) j (r' j) y') (fun c j X₁ hc ⟨i1, i2, i3, i4, i5⟩ => by
      have hj := seat_old hc
      obtain ⟨m, k', e, hm, hd, hl, hk, hne, last, one'⟩ := hr j hj
      obtain ⟨y', X', p, m1, m2, m3⟩ := play_reply (OK := OK) (OG := OG) (s := s) (z := z) (held := held (task ρ₀) L (body <| y ·) j)
        (giv' := if cs.length = 1 then (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j).given else giv j) g i1 hc (e ▸ i2 c le_rfl j hc)
        one' last (fun i hi => ⟨i3 i hi, (B.all i hi).2⟩) (v := ((sentOf (r h)).coin.getD (0, 0, 1, 0), g₀)) (fun i hi => by
          obtain ⟨m', _, e', hm', -⟩ := hr i hi
          rw [e', hm, echo_old hj hi]; exact hm') lt (hm ▸ Enter.echoAt_one) (fun h => by rw [hm, h]; simp [echoAt]) rfl B.first i4
        (fun e he => hO e (echo_old hj ho _ ▸ hm ▸ he)) (by simp only [hm, Enter.echoAt_one]; rfl) (fun x hx => by
          have := hd.apply (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j) (c := x)
            (x := if cs.length = 1 then (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j).given else giv j)
            (fun h => if_pos (Enter.echoAt_one.1 (hm ▸ h))) fun _ h2 _ => by
              obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
              simp [hx e' hn, relay, e, hn, hh, show (sentOf (.inr (m, k'))).echo = m.echo from rfl]
          rw [← this] at hk
          by_cases h0 : cs = []
          · rw [← hl h0 _ (MoulinUnaided.Whole.DigestLayer.digits (k.A.of (k.A.sid (rid k ρ₀))))] at hk
            refine (congrArg (fun x => Enter.Hops (k' x) (r' j)) ?_).mpr hk
            rw [Got.mk.injEq]
            exact ⟨by simp only [read, if_pos h0, b, Enter.common_congr hb]; rfl, congrFun (Enter.held_congr hb) _, rfl, rfl,
              by simp [relay, e, sentOf], rfl⟩
          · refine (congrArg (fun x => Enter.Hops (k' x) (r' j)) ?_).mpr hk
            rw [Got.mk.injEq]
            exact ⟨by simp only [read, if_neg h0, b, Enter.common_congr hb]; rfl, congrFun (Enter.held_congr hb) _, rfl, rfl,
              by simp [relay, e, sentOf], rfl⟩) hne
      refine ⟨y', X', p, ⟨m1, fun c' l i hi => (i2 c' (by omega) i hi).keep m2 (by omega) (Enter.seat_ne hc hi (by omega)),
        fun i hi => (i3 i hi).keep m2 (.inr (by simp)), fun ne c' i hi => ?_,
        fun e ds i σ l q => m2.tags e ds i σ (.inr l) (i5 e ds i σ l q)⟩, fun i hi => ?_, fun c' l y' q i hi =>
          ⟨(q i hi).1.keep m2 l.ne (Enter.seat_ne hc hi l.ne), (q i hi).2.1.keep m2 (.inl (Enter.seat_ne hc hi l.ne)), (q i hi).2.2⟩⟩
      · by_cases e : c' = c
        · rw [e, m3.1.rid.2]; simp
        · rw [(m2.runs c' e).2.2.1]; exact i4 ne c' i hi
      · obtain rfl := Option.some.inj (hc.symm.trans hi); exact m3)
    ⟨B.glob.more _, fun c _ j hc => (B.seat c j hc).1, fun i hi => (B.all i hi).1, fun ne c j hc => (by
      rw [(B.seat c j hc).1.rid.2, if_neg ne]; simp), fun _ _ _ _ _ => id⟩
  refine ⟨_, y', X', p, ⟨inv.1, fun c j hc => q c j hc j hc, fun _ i hi => ?_⟩, inv.2.2.2.2⟩
  rcases cs with _ | ⟨a, cs⟩
  · exact (B.all i hi).2.aux
  · exact B.first (List.cons_ne_nil _ _) i hi
omit hh in
theorem play_starts (ht : (task (G := G) ρ₀).Ok) (hR : 0 < G.coins)
    (hr : ∀ j ∈ (task (G := G) ρ₀).old, Enter.Hops (crew (scene (ρ k) s (task ρ₀)) j) (r j) ∧ r j ≠ .inl none ∧ waits (r j) = none) :
    ∃ y X, Plays K dr OK OG s z (roll (task ρ₀) fun _ j => go (.start j (task ρ₀) 0) (passed (k := k) (fun _ => none) j)) (empty k) y X ∧
      Rest K dr sl ρ₀ [] (fun _ => 0) r y X ∧ (fun j => nonce (y j)) = 0 := by
  obtain ⟨y, X, p, B, q, off⟩ := play_roll (K := K) (dr := dr) (OK := OK) (OG := OG) (s := s) (z := z) (ρ₀ := ρ₀) (X := empty k)
    (fun _ j => go (.start j (task ρ₀) 0) (passed (k := k) (fun _ => none) j)) (fun c X => Begun K ρ₀ X c)
    (fun c y X => ∀ j, (seatsOf ρ₀)[c]? = some j → Pos k ρ₀ sl X [] 0 j (r j) c ∧ Told k ρ₀ K dr sl [] j (r j) y) (fun c j X hc B => by
      obtain ⟨y, X', p, B', P, T, kp⟩ := play_start (OK := OK) (OG := OG) (s := s) (z := z) g ht hR hc B (hr j (seat_old hc)).1
        (hr j (seat_old hc)).2.1 (hr j (seat_old hc)).2.2
      refine ⟨y, X', p, B', fun i hi => Option.some.inj (hc.symm.trans hi) ▸ ⟨P, T⟩, fun c' l y' q i hi => ⟨⟨(kp c' l).1 ▸ (q i hi).1.run,
        ⟨by rw [B'.book]; rfl, B'.keys.2.2.1 c'⟩, nofun, fun _ => ⟨B'.keys.2.2.2 _, (kp c' l).2 ▸ ((q i hi).1.own rfl).2⟩,
        by simp [B'.passed.2]⟩, (q i hi).2⟩⟩)
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, nofun⟩
  refine ⟨y, X, p, ⟨⟨B.len.1, B.passed.1, B.kept, fun c j hc => B.made c (List.getElem?_eq_some_iff.1 hc).1 j hc, by simp [B.book],
    by simp [B.book, MoulinUnaided.Whole.DigestLayer.Book.empty], by simp [B.book, MoulinUnaided.Whole.DigestLayer.Book.empty], by simp [B.book, MoulinUnaided.Whole.DigestLayer.Book.empty], ⟨B.keys.1, B.keys.2.1⟩,
    fun c j _ h => absurd (B.keys.2.2.1 c) h, fun c _ => ⟨by rw [B.book]; rfl, B.keys.2.2.1 c⟩, fun _ _ _ => B.keys.2.2.2 _,
    fun c _ _ h => absurd (B.keys.2.2.1 c) h, B.spare, B.len.2, by simp [B.passed.2], B.low⟩, fun c j hc => ⟨(q c j hc j hc).1, ?_, (q c j hc j hc).2⟩, fun h => absurd rfl h⟩,
    funext fun j => ?_⟩
  · have := (hr j (seat_old hc)).2.2
    exact ⟨by simp [sends, this], by simp [this], by simp [sends, this]⟩
  · by_cases hj : j ∈ seatsOf ρ₀
    · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hj
      exact ((q c j hc j hc).2.first rfl).1
    · rw [off j hj]; rfl
theorem play_gate' {giv} {a : MoulinUnaided.Box.Party G → Kept (E G)} {e o z'} (B : Rest K dr sl ρ₀ cs giv r y X) (len : cs.length = 21)
    (hr : ∀ j ∈ (task (G := G) ρ₀).old, r j = .inl (some (a j))) (he : ∀ b ∈ X.w.runs[0]?, X.w.entry (ρ k) s b = some e)
    (en : Walk OK ((W G).K.enter ((side k.pk).sid (k.A.of (k.A.sid (rid k ρ₀)))) e z) (some o, z')) :
    ∃ y' π v', Under (top OK OG k) (linked k idle).host (go (.gate 0) (passed y h)) (pack K dr s z X) y'
      (pack K dr s ((side k.pk).refinal (task ρ₀).old π z').2 (X.opened ρ₀ cs v')) ∧
      y'.any (·.1.1.isSome) ∧ v'.lost = X.v.lost ∧ v'.keys = X.v.keys := by
  have ho : h ∈ (task (G := G) ρ₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have h0 : (seatsOf ρ₀)[0]? = some h := by rw [← List.head?_eq_getElem?, seatsOf, MoulinUnaided.Whole.DigestLayer.parties, List.head?_append, hh]; rfl
  have ne : cs ≠ [] := fun e => by simp [e] at len
  have snd (i) (_ : i ∈ (task (G := G) ρ₀).old) : sends cs.length (r i) = some .final := if_pos len
  obtain ⟨P, -⟩ := B.seat 0 h h0
  obtain ⟨b, hb, e1, e2, -⟩ := P.run
  have hd : (honest (task (G := G) ρ₀).old).head? = some h := by
    rw [honest]; exact (Enter.honest_old g.honest).symm ▸ hh
  have sn := seen_of hb
  rw [e1, e2] at sn
  rw [hr h ho] at hb
  have mv := gates (K := (W G).on (pure 0)) (O := OK) (ρ := ρ k) (s := s) hb (by simpa [Run.Leads, landed, e1, e2] using hd) rfl
    B.glob.passed (fun j hj => by
      have hj : j ∈ (task (G := G) ρ₀).old := mem_all.1 (by simpa [landed, e2, Echo.senders] using (mem_sdiff.1 hj).1)
      obtain ⟨τ, q, -⟩ := (B.all j hj).1.tag _ (snd j hj)
      simp [landed, e2, q]) (he _ hb) en
  have r1 : X.b.rid 0 = some (rid k ρ₀) := P.rid.1.trans (if_neg ne)
  have v0 {v : View (E G) (Item G)} (e : v.runs = seenOf X.w) :
      X.b.sees v 0 = some (began k ρ₀ h, (task ρ₀, cs), waits (r h)) := B.glob.sees h0 (e ▸ sn)
  have dec (i : Decidable (h ∈ (task (G := G) ρ₀).old ∧ cs.length = 21 ∧ 0 ∈ X.b.met)) : @decide _ i = true :=
    decide_eq_true ⟨ho, len, P.met (by omega)⟩
  have aim (v : View (E G) (Item G)) (e : v.runs = seenOf X.w) : X.b.aim k.A (stack k idle) v (.gate 0) =
      some ⟨0, h, task ρ₀, .test (.inl .final) (chain k ρ₀ cs) fun _ => []⟩ := by
    simp only [Book.aim, v0 e, Option.filter, began, r1]
    erw [if_pos (dec _)]
    rfl
  have D := MoulinUnaided.Engine.Witness.Walk.below (A := k.A) (nb := k.nb) (b := X.b) (x := .gate 0) (done := .gated 0)
    (y := .gate 0 (k.A.of (k.A.sid (rid k ρ₀)))) (b' := { X.b with gates := [hold k ρ₀ cs] }) (looks (OK := OK)) aim (fun v e => by
      have : v.runs.findIdx? (fun y => (honest (task (G := G) ρ₀).old).head? = some y.1 ∧ y.2.1 = (task ρ₀, cs)) =
          some 0 := by
        rcases hv : v.runs with _ | ⟨x, l⟩ <;> rw [← e, hv] at sn
        · cases sn
        · obtain rfl := Option.some.inj sn
          simp [List.findIdx?_cons, hd]
      rw [Book.deed]
      erw [aim v e]
      simp only [v0 e, r1, Option.bind_some, B.glob.bare.1, List.not_mem_nil, false_imp_iff, implies_true, decide_true, Option.filter,
        if_true, began]
      erw [this]
      rfl)
    ((does (acts_move (name := sidOf) (OG := OG) (K := K) (u := X.c) (x := .pass 0 _) nofun nofun nofun mv)).cmap _) fun v v' e _ => by
      simp only [Book.note, v0 e, r1, Option.map_some, Option.bind_some, Option.getD_some, B.glob.bare.1]
      rfl
  obtain ⟨π, v', p, q⟩ := Path.gated' (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K) (f := k.A.through k.f) (k := dr)
    (e := passed y h) (u := X.u) (v := X.v) D (g.lt h0) (by simp [B.glob.out.1]) g.honest (P.rid.2.trans (if_neg ne)) g.sym
    (fun a ha => (Enter.place_of ha).elim fun c' hc => B.glob.keys c' a hc (by rw [(B.seat c' a hc).1.rid.2, if_neg ne]; simp))
    (mem_all.2 ho) (.inr ⟨_, _, _, rfl, relayed B.glob List.suffix_rfl B.all ho snd (fun i hi => by rw [hr i hi]; rfl) ne nofun⟩) rfl
  exact ⟨_, _, v', Under.call (walk_keyed p), rfl, q⟩
theorem play_loop' {L g₀ ns kp} (hn : ns = 0) (hk : ∀ j ∈ (task (G := G) ρ₀).old ∪ (task ρ₀).new, (kp j).isSome) (ls : List ℕ) :
    ∀ p r (past : MoulinUnaided.Box.Party G → List (Got (E G))) σ₀, p + ls.length = 21 → Ahead (task ρ₀) L g₀ kp r →
    (∀ j ∈ (task (G := G) ρ₀).old, (past j).length = p ∧
      (r j).Obeys True ((List.range' p ls.length).map (echoAt (task ρ₀) 14 j)) fun rs => Enter.Keeps (past j ++ rs)) →
    (p = 0 → ∀ j ∈ (task (G := G) ρ₀).old, ∀ m k', r j = .inr (m, k') → Blind k') →
    ∃ (vals : ℕ → Val (E G)) (past' : MoulinUnaided.Box.Party G → List (Got (E G))) (σ : _), (∀ j ∈ (task (G := G) ρ₀).old, ∀ a ∈ kp j, Enter.Keeps (past' j) a) ∧
      ∀ OG : Point (E G) → Val (E G),
      (∀ i ≥ p, ∀ e ∈ echoAt (task ρ₀) 14 h i, ∀ a, OG (a, e, 0) = vals i) → ∀ cs y X, cs.length = p →
      Rest K dr sl ρ₀ cs (gave past) r y X → (2 ≤ p → One ρ₀ X cs σ₀) →
      ∃ y' X' cs' r', Plays K dr OK OG s z (ls.foldlM (flight (task ρ₀) L ns) y) X y' X' ∧ Rest K dr sl ρ₀ cs' (gave past') r' y' X' ∧
        cs'.length = 21 ∧ (∀ j ∈ (task (G := G) ρ₀).old, r' j = .inl (kp j)) ∧ One ρ₀ X' cs' σ := by
  have ho : h ∈ (task (G := G) ρ₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  induction ls with
  | nil =>
    intro p r past σ₀ len hA hO _
    suffices q : ∀ j ∈ (task (G := G) ρ₀).old, r j = .inl (kp j) from
      ⟨fun _ => ((0, 0, 1, 0), 0), past, σ₀, fun j hj a ha => by
        have := (hO j hj).2
        rw [q j hj] at this
        simpa using (this a ha).2, fun _ _ cs y X e B o => ⟨y, X, cs, r, Under.pure _, B, e.trans len, q, o (by simp at len; omega)⟩⟩
    intro j hj
    refine hA.elim (· j (mem_all.2 hj)) fun hA => ?_
    have h1 := hA.1 j (mem_all.2 hj)
    obtain ⟨_, h2⟩ := hO j hj
    rcases e : r j with o | ⟨m, k'⟩ <;> rw [e] at h1 h2
    · cases h1
    · obtain ⟨_, e, -⟩ := h2; cases e
  | cons n ls ih =>
    intro p r past σ₀ len hA hO hB
    obtain ⟨hS, n', hn'⟩ := hA.resolve_left fun hA => by
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hk h (mem_all.2 ho))
      obtain ⟨_, this⟩ := hO h ho
      rw [hA h (mem_all.2 ho)] at this
      simpa [List.range'] using (this a ha).1
    obtain ⟨r', h1, h2⟩ := together_round ⟨h, mem_all.2 ho⟩ hn' hk
    have h3 : ∀ j ∈ (task (G := G) ρ₀).old, ∃ m k', r j = .inr (m, k') ∧ m.echo = echoAt (task ρ₀) 14 j p ∧ Enter.Deaf True m.echo k' ∧
        Enter.Hops (k' (relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j)) (r' j) ∧
        (r' j).Obeys True ((List.range' (p + 1) ls.length).map (echoAt (task ρ₀) 14 j))
          fun rs => Enter.Keeps (past j ++ relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j :: rs) := by
      intro j hj
      have g1 := hS j (mem_all.2 hj)
      obtain ⟨_, g2⟩ := hO j hj
      have g3 := h1 j (mem_all.2 hj)
      rcases e : r j with o | ⟨m, k'⟩
      · simp [e] at g1
      rw [e] at g2
      simp only [e, Sum.elim_inr] at g3
      obtain ⟨es, e', hd, ho⟩ := g2
      obtain ⟨e1, rfl⟩ := List.cons.inj e'
      exact ⟨m, k', rfl, e1.symm, hd, g3, (ho _).hops g3⟩
    simp only [List.length_cons] at len
    obtain ⟨vals, past', σ, kq, hv⟩ := ih (p + 1) r' (fun j => past j ++ [relay (task ρ₀) L g₀ (fun i => sentOf (r i)) j])
      (if p = 1 then fun i => (sentOf (r i)).dealing else σ₀) (by omega) h2
      (fun j hj => let ⟨_, _, q⟩ := h3 j hj; ⟨by simp [(hO j hj).1], by simpa using q.2.2.2.2⟩) nofun
    refine ⟨Function.update vals p ((sentOf (r h)).coin.getD (0, 0, 1, 0), g₀), past', σ, kq, fun OG hO' cs y X e B o => ?_⟩
    subst e
    obtain ⟨b, y', X', p1, B', kt⟩ := play_round (OK := OK) (OG := OG) (s := s) (z := z) (n := n) (r' := r') g hh hn B (by omega) (fun j hj => by
      obtain ⟨m, k', e, a1, a2, a3, a4⟩ := h3 j hj
      have ne := Enter.Ahead.ne h2 hk (mem_all.2 hj)
      refine ⟨m, k', e, a1, a2, fun h0 => hB (congrArg _ h0) j hj m k' e, a3, ne, ?_⟩
      rcases e' : r' j with (_ | a) | ⟨m', k''⟩ <;> rw [e'] at a4
      · exact absurd e' ne
      · have := (a4 a rfl).1
        simp only [List.map_eq_nil_iff, List.range'_eq_nil_iff] at this
        exact ⟨by simp; omega, by simp [waits]; rintro rfl; simp at len; omega⟩
      · obtain ⟨es, e₁, -⟩ := a4
        rcases ls with _ | ⟨_, ls⟩
        · cases e₁
        simp only [List.length_cons] at len
        refine ⟨by simp; omega, ?_⟩
        rw [show waits (.inr (m', k'')) = _ from (List.cons.inj e₁).1.symm, Enter.echoAt_one, ← List.length_eq_zero_iff]
        omega) fun e he a => (hO' _ le_rfl e he a).trans (Function.update_self ..)
    obtain ⟨y₂, X₂, cs₂, r₂, p2, q⟩ := hv OG (fun i hi e he a => (hO' i (by omega) e he a).trans
      (Function.update_of_ne (by omega) ..)) _ y' X' rfl (B'.congr fun j hj => by
        have hl := (hO j hj).1
        rcases hp : past j with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [gave, ← hl, hp]) fun l i hi => by
      have ne : cs ≠ [] := fun e => by simp [e] at l
      rw [show (b :: cs).getLast? = cs.getLast? by rcases cs with _ | ⟨c, cs⟩; exacts [absurd rfl ne, rfl]]
      split
      · next e =>
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 e
        obtain ⟨m, k', e', a1, -⟩ := h3 i hi
        exact kt _ _ _ _ (by simp) ((B.all i hi).1.tag .one (by simp [sends, waits, e', a1, Enter.echoAt_one]))
      · next e =>
        refine kt _ _ _ _ ?_ (o (by omega) i hi)
        rcases cs.getLast? with _ | c <;> simp [ne]
    exact ⟨y₂, X₂, cs₂, r₂, by rw [List.foldlM_cons]; exact Under.bind p1 p2, q⟩
end Moulin.Proof.Late.Wit.Few
