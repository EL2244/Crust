import MoulinUnaided.Proof.Whole.Flat.PathGateRound
open MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Lines MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness
open MoulinUnaided.Engine.Witness.Walk hiding Shows st does acts_reply below mid
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew Ahead echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.DigestLayer.Lines (wide widen)
open MoulinUnaided.Whole.Pairwise.OnHosts.Path (walk_keyed)
open MoulinUnaided.Whole.ProtocolView.Path (st ring shown Shows)
open MoulinUnaided.Whole.ProtocolView.Path.Flat (does acts_reply acts_gate)
open Moulin.Proof.Late.Wit (At E task T op Halt waits sends Others old_new mem_all keyed_iff place at_head mem_of_lookup all_old filter_self echo_old Blind blind index)
variable {G : Box.Setup} {π : Plan G} {sl : Slots π} {OK : (z : (V G).Z) → (V G).V z} {OG : Point (E G) → Val (E G)} {X : Board π}
  {z : (V G).σ} {c : ℕ} {j h : Box.Party G} {cs : List (Common (E G))} {r : Box.Party G → Moulin.Proof.Late.Wit.Halt G} {y : Box.Party G → Said π.k}

def zero : (V G).σ := ([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩)
variable (π) in
def empty : Board π := ⟨{ Notes.init with host := hosts π.dr.pk π.ρ π.keys }, .empty, .empty, ⟨[], [], [], []⟩,
  ⟨[], [], false, hosts π.dr.pk π.ρ π.keys⟩, []⟩
theorem enters (hR : 0 < G.R) {e : Outputs (E G)} (he : e.t = π.t) (v) : ∃ y z', Walk OK ((V G).enter v e zero) (some y, z') := by
  obtain ⟨t, a, b, c, d⟩ := e
  obtain rfl : t = π.t := he
  have : ∃ y z', Walk OK (PadLayer.enter true v.1 ⟨π.t, a, b, c, d⟩ ⟨(.init, []), fun _ => none, 0⟩) (some y, z') := by
    rw [PadLayer.enter, Join.enter, if_pos (show Join.Takes π.t State.init from hR)]
    exact ⟨_, _, (Walk.unif 0).map _⟩
  obtain ⟨y, z', h⟩ := this
  exact ⟨y, _, h.map _⟩
theorem unflagged {t : (OneWorld.linked π.k π.Φ).σ} {b : DigestLayer.Book (E G) (Item G)} (h1 : t.2.2.2.2.lost = false) (h2 : t.2.2.2.1.1 = π.dr.pk)
    (h3 : b.names = []) (h4 : ¬ b.Lost π.A π.B) (h5 : ∀ x, (t.2.2.2.1.2.lines x).1 = b ∨ (t.2.2.2.1.2.lines x).1 = .empty) :
    Wit.Unflagged π.s π.k t := by
  refine ⟨h1, ?_, fun x => ?_⟩
  · rintro ⟨x, -, -, -, ⟨y, hy, -⟩, -⟩
    rcases h5 x with e | e <;> simp only [e, h3] at hy <;> cases hy
  · rw [h2]
    rcases h5 x with e | e <;> rw [e]
    · exact h4
    · rintro (l | ⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩ | ⟨_, ⟨⟩, -⟩)
      exact l List.nodup_nil
theorem refit_book (born b u y t pads o x) : let L := ((OneWorld.seen π.k π.Φ).refit (π.l, y) t none pads (o, rows π born b u)).2.2.lines
    (L x).1 = b ∨ (L x).1 = .empty := by
  let L₀ := Function.update (Lines.start (Lines.one π.s π.k idle)) π.l (b, u)
  show (Function.update L₀ π.l ((L₀ π.l).1, _) x).1 = _ ∨ (Function.update L₀ π.l ((L₀ π.l).1, _) x).1 = _
  by_cases e : x = π.l
  · subst e
    simp only [L₀, Function.update_self, true_or]
  · simp only [L₀, Function.update_of_ne e]
    exact .inr rfl
variable (g : Good π) (hh : (honest π.t.old).head? = some h)
include g hh
omit hh in
theorem play_starts (ht : π.t.Ok) (hR : 0 < G.coins) (ne : Nonempty (Fin π.k.N.cap)) (hr : ∀ j ∈ π.t.old,
      Enter.Hops (crew (scene π.law (π.blk.str π.blk) π.t) j) (r j) ∧ r j ≠ .inl none ∧ waits (r j) = none) :
    ∃ sl y X, Plays OK OG z (Wit.turns π.t fun _ j => Wit.go (.start j π.t 0) (opening π)) (empty π) y X ∧
      Rest sl [] (fun _ => 0) r y X ∧ (fun j => nonce (y j)) = 0 := by
  obtain ⟨y, X, p, B, q, off⟩ := play_roll (OK := OK) (OG := OG) (z := z) (X := empty π)
    (fun _ j => Wit.go (.start j π.t 0) (opening π)) (fun c X => Begun X c) (fun c y X => ∀ j, π.hon[c]? = some j →
      ∃ σ, ∀ sl : Slots π, sl j = σ → Pos π sl X [] 0 j (r j) c ∧ Told π sl [] j (r j) y) (fun c j X hc B => by
      obtain ⟨y, X', p, B', P, kk, kp⟩ := play_start (OK := OK) (OG := OG) (z := z) g ht hR hc B (hr j (seat_old hc)).1
        (hr j (seat_old hc)).2.1 (hr j (seat_old hc)).2.2
      refine ⟨y, X', p, B', fun i hi => Option.some.inj (hc.symm.trans hi) ▸ P, fun c' l y' q i hi => (q i hi).imp fun σ q sl e =>
        ⟨⟨(kp c' l).1 ▸ (q sl e).1.run, ⟨by rw [B'.book]; rfl, B'.keys.2.2.1 _⟩, nofun,
          fun _ => ⟨B'.keys.2.2.2 _, (kp c' l).2 ▸ ((q sl e).1.own rfl).2⟩, by simp [B'.passed.2],
          fun n l => kk _ ((q sl e).1.kept n l)⟩, (q sl e).2⟩⟩)
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun, nofun, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ⟨rfl, fun _ => le_rfl⟩, fun _ => rfl⟩
  have : ∀ j, ∃ σ, ∀ c, π.hon[c]? = some j → ∀ sl : Slots π, sl j = σ → Pos π sl X [] 0 j (r j) c ∧ Told π sl [] j (r j) (y j) := fun j => by
    by_cases hj : j ∈ π.hon
    · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hj
      obtain ⟨σ, a⟩ := q c j hc j hc
      refine ⟨σ, fun c' hc' => ?_⟩
      obtain rfl : c' = c := by_contra fun ne => More.cast_ne hc hc' ne rfl
      exact a
    · exact ⟨fun _ => ne.some, fun c hc => absurd (List.mem_of_getElem? hc) hj⟩
  choose sl q using this
  refine ⟨sl, y, X, p, ⟨⟨B.len.1, B.passed.1, B.kept, fun c j hc => B.made c (List.getElem?_eq_some_iff.1 hc).1 j hc, by simp [B.book],
    by simp [B.book, DigestLayer.Book.empty], by simp [B.book, DigestLayer.Book.empty], by simp [B.book, DigestLayer.Book.empty], ⟨B.keys.1, B.keys.2.1⟩,
    fun c j _ h => absurd (B.keys.2.2.1 _) h⟩, fun c j hc => ⟨(q j c hc sl rfl).1, ?_, (q j c hc sl rfl).2⟩, fun h => absurd rfl h⟩,
    funext fun j => ?_⟩
  · have := (hr j (seat_old hc)).2.2
    exact ⟨by simp [sends, this], by simp [this], by simp [sends, this]⟩
  · by_cases hj : j ∈ π.hon
    · obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hj
      exact ((q j c hc sl rfl).2.first rfl).1
    · rw [off j hj]; rfl
theorem play_gate {giv} {a : Box.Party G → Moulin.Engine.Kept (E G)} {out} (hR : 0 < G.R) (B : Rest sl cs giv r y X) (len : cs.length = 21)
    (hr : ∀ j ∈ π.t.old, r j = .inl (some (a j))) (hout : (a h).out = some out) :
    ∃ y' t, Path π OK OG (Wit.go (.gate 0) (got π sl h cs r y)) (pack zero X) y' t ∧ y'.any (·.1.1.isSome) ∧ Wit.Unflagged π.s π.k t.2 := by
  have ho : h ∈ π.t.old := seat_old (head_zero hh)
  have h0 := head_zero hh
  have ne : cs ≠ [] := fun e => by simp [e] at len
  have snd (i) (_ : i ∈ π.t.old) : sends cs.length (r i) = some .final := if_pos len
  obtain ⟨P, -⟩ := B.seat 0 h h0
  obtain ⟨b, hb, e1, e2, -⟩ := P.run
  have hd := hh
  have sn := shown_of hb e2
  have sn' := looks_of hb
  rw [e1] at sn
  rw [hr h ho] at hb
  obtain ⟨e, he, et⟩ : ∃ e, X.w.entry π.law noStr (landed b (.inl (some (a h)))) = some e ∧ e.t = π.t :=
    ⟨_, by simp only [World.entry, landed, e2, Option.bind_eq_bind, Option.bind_some, hout]; rfl, rfl⟩
  obtain ⟨o, z', en⟩ := enters (OK := OK) hR et ((ProtocolLayer.side π.k.pk).sid (π.A.of (π.A.sid (rid π))), π.K)
  have mv := gates (K := V G) (O := OK) (ρ := π.law) (s := noStr) hb (by simpa [Run.Leads, landed, e1, e2] using hd) rfl
    B.glob.passed (fun j hj => by
      have q₀ := (mem_sdiff.1 hj).2
      have hj : j ∈ π.t.old := mem_all.1 (by simpa [landed, e2, Echo.senders] using (mem_sdiff.1 hj).1)
      obtain ⟨τ, q, -⟩ := (B.all j (mem_sdiff.2 ⟨hj, q₀⟩)).1.tag _ (snd j hj)
      simp [landed, e2, q]) he en
  obtain ⟨uc, act⟩ := acts_gate (τ := π.τ) (name := sidOf) (gate := fun no => (recOf no).run) (OG := OG) sn'
    (B.glob.made 0 h h0).2 mv
  have r1 : X.b.rid 0 = some (rid π) := P.rid.1.trans (if_neg ne)
  have v0 {v : View (E G) (Item G)} (e : v.runs = ProtocolView.Path.shown X.w) :
      X.b.sees v 0 = some (began π h, (π.t, cs), waits (r h)) := B.glob.sees h0 (e ▸ sn)
  have dec (i : Decidable (h ∈ π.t.old ∧ cs.length = 21 ∧ 0 ∈ X.b.met)) : @decide _ i = true :=
    decide_eq_true ⟨ho, len, P.met (by omega)⟩
  have aim (v : View (E G) (Item G)) (e : v.runs = ProtocolView.Path.shown X.w) : X.b.aim π.A π.B v (.gate 0) =
      some ⟨0, h, π.t, .test (.inl .final) (chain π cs) fun _ => []⟩ := by
    simp only [Book.aim, v0 e, Option.filter, began, r1]
    erw [if_pos (dec _)]
    rfl
  have D := below (X := X) (off := vector π sl h cs r y (some .final)) (x := .gate 0) (done := .gated 0)
    (d := .gate 0 (π.A.of (π.A.sid (rid π)))) (b' := { X.b with gates := [hold π cs] }) aim (fun v e => by
      have : v.runs.findIdx? (fun y => (honest π.t.old).head? = some y.1 ∧ y.2.1 = (π.t, cs)) =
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
    ((does act).cmap _) (fun v v' e _ => by
      simp only [Book.note, v0 e, r1, Option.map_some, Option.bind_some, Option.getD_some, B.glob.bare.1]
      rfl) trivial
  have all (a) (ha : a ∈ π.Crew) := (place_of ha).elim fun c' hc =>
    B.glob.keys c' a hc (by rw [(B.seat c' a hc).1.rid.2, if_neg ne]; simp)
  obtain ⟨pads, u', v', p, q⟩ := Path.goes_in (S := OneWorld.seen π.k π.Φ) (K := π.k.K) (f := π.f) (k := π.dr)
    (e := got π sl h cs r y) (u := X.u) (v := X.v) D (g.room h0) ⟨by simp [B.glob.out.1], g.small⟩ (P.rid.2.trans (if_neg ne))
    (all h (seat_hon h0)) (relayed g B.glob List.suffix_rfl B.all (seat_hon h0) snd (fun i hi => by rw [hr i hi]; rfl) ne nofun all) rfl
  exact ⟨_, _, passes rfl (walk_keyed p), rfl, unflagged (b := { X.b with gates := [hold π cs] })
    (congrArg Prod.fst (q.trans B.glob.out.2)) rfl B.glob.bare.2.1 (B.glob.clean _) fun x => refit_book ..⟩
end MoulinUnaided.Whole.Committees.Wit.Even
