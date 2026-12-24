import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyChain
import Refine.MoulinMajorityFull.Proof.KeyShareGame
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β B W γ : Type}

section
variable {K : Kem} {view : γ → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G γ}
theorem Joined.secrets (h : Joined K view d s c p) {l : Link G} (hl : s.1.1.links[c]? = some l) :
    Same l p.H.l ∧ Secrets s.2.1 l p.H := by
  rcases h with ⟨_, _, ⟨l', _, _, _, _, e, a, b, _⟩, _⟩ | ⟨_, _, _, _, ⟨l', _, _, _, _, e, a, b, _⟩, _⟩ <;>
    (obtain rfl := Option.some_inj.1 (hl.symm.trans e); exact ⟨a, b⟩)
theorem store_pairs (hG : G.Ok) (h : Joined K view d s c p) (hn : 1 ≤ p.H.l.n)
    (home : newHome p.H.l.task = some (G.committee p.H.l.party)) {l : Link G} (hl : s.1.1.links[c]? = some l) {r : Saved}
    (fits : r.Fits) (hA : r.At p.H.l.party p.H.keys) : ∀ i ∈ G.members (G.committee p.H.l.party), i ≠ p.H.l.party →
      s.2.1.pairs.getD (l.keys i) [] = r.clear.pair (G.point i) ∧ l.keys i < s.2.1.pairs.length := fun i hi ne => by
  obtain ⟨same, sec⟩ := h.secrets hl
  have mem : i ∈ l.task.partyList ++ l.task.receiverList := by
    rw [same.t]
    generalize p.H.l.task = t at home
    cases t with
    | keygen ρ => cases home; exact List.mem_append_left _ ((Finset.mem_sort _).2 hi)
    | batch => cases home
    | reshare S key ρ => cases home; exact List.mem_append_right _ ((Finset.mem_sort _).2 hi)
  obtain ⟨e, lt⟩ := sec.keys i mem (same.party ▸ ne) (.inl (same.n ▸ hn))
  refine ⟨?_, lt⟩
  rw [e, Saved.clear_pair fits (hG.1 i).1 fun u => ne ((hG.2 _).1.injOn hi (by simp [Setup.members]) (u.trans hA.party)),
    hA.pairs i hi ne]
end
theorem store_late {k : Kit G} {X : Tables} {ch : Pick} {view : γ → Ending} {d : Duty G} {s : OnState G} {c : ℕ}
    {p : Paused G γ} (h : Joined k.K view d s c p) {cm pr : Bytes} {f : Feed} {z : Party G × KeyInfo × Vals}
    (u : (joined (wireAt k X ch (.reply c cm pr) s.1.1 (s.1.2.2, s.2) f).2.1).1.2.2.2.stored = z :: s.1.2.2.2.stored) :
    ∃ a ∈ s.1.2.2.2.runs, a.transcript.task = p.H.l.task := by
  rcases h with ⟨_, _, ⟨l, e, _, _, _, hl, -, -, hat, -⟩, -⟩ | ⟨_, _, _, _, ⟨l, e, a, _, _, -, -, -, -, ha, hL, -⟩, -⟩
  · have := Cored.wire_same (k := k) (X := X) (ch := ch) s (.reply c cm pr) f fun ⟨_, _, a, b⟩ => by
      rw [hl] at a; cases a; rw [hat] at b; cases b
    exact absurd (u.symm.trans this) (List.cons_ne_self _ _)
  · exact ⟨a, List.mem_of_getElem? ha, hL.task⟩

variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Box.X Bool} {X : Tables} {pq : QParts B W}

structure StoreReady (t : Beside k N fin out last) (rn : RunOf G) (dL : Duty G) (tL : MoulinMajority.Task G) (key : KeyInfo) (l : Link G)
    (H : Here G) : Prop where
  laid : Laid G (G.committee H.l.party) dL.committee
  point : dL.point = G.point H.l.party
  origin : dL.origin = [] ∨ dL.origin.length = 64
  keys : ∀ i ∈ G.members (G.committee H.l.party), i ≠ H.l.party → (H.keys i).length = 64
  originIs : dL.origin = rn.origin
  home : ∃ x ∈ t.st.committees, x.1 = G.committee rn.party ∧ x.2.1 = dL.committee ∧ x.2.2 = rn.storedUnder
  new : newHome tL = some (G.committee rn.party)
  dutyCommittee : (G.committee rn.party, rn.storedUnder) ∈ t.held.committees
  pairs : ∀ r : Saved, r.Fits → r.At H.l.party H.keys → ∀ i ∈ G.members key.committee, i ≠ rn.party →
    t.below.2.1.pairs.getD (l.keys i) [] = r.clear.pair (G.point i) ∧ l.keys i < t.below.2.1.pairs.length

theorem store_ready (hG : G.Ok) {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) (long : PairsLong t.below.2.1) {rn : RunOf G} {cm pr : Bytes}
    (hS : (rn.heard X cm pr).Stores) {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {pp : Paused G γ}
    (hJ : Joined k.K view dL t.below rn.c pp) (hat : rn.At tL pp.H) (hw : rn.Writes t.st.committees dL tL) {key : KeyInfo} {l : Link G}
    {H : Here G} (hl : t.below.1.1.links[rn.c]? = some l) (hhome : newHome pp.H.l.task = some key.committee)
    (hseat : H.l.party = pp.H.l.party) (hkeys : H.keys = pp.H.keys) : StoreReady t rn dL tL key l H := by
  replace hS : rn.Stores := by
    obtain ⟨a, b, -⟩ := Send.heard_kind (X := X) (r := rn) cm pr
    unfold RunOf.Stores at hS ⊢; rwa [a, b] at hS
  obtain ⟨point, origin, home, ⟨x, hx, x1, x2, x3⟩, o1, o4⟩ := hw hS.1
  obtain ⟨task, seat, fl⟩ := hat
  have hn : 1 ≤ pp.H.l.n := by
    have := (fl (by rcases hS.1 with e | e <;> omega)).2
    have := hS.2
    unfold storesAt at this
    split at this <;> omega
  have home' : newHome pp.H.l.task = some (G.committee pp.H.l.party) := by rw [task, seat]; exact home
  have kh : key.committee = G.committee rn.party := by rw [← seat]; exact Option.some_inj.1 (hhome.symm.trans home')
  have es : H.l.party = rn.party := hseat.trans seat
  refine ⟨by rw [es, ← x1, ← x2]; exact ht.committees.bytes x hx, es ▸ point, ?_, ?_, origin, ⟨x, hx, x1, x2, x3⟩, home, ?_,
    fun r fits hA => ?_⟩
  · rw [origin]; rcases hS.1 with e | e
    exacts [.inl (o1 e), .inr (o4 e).1]
  · rw [hseat, hkeys]; exact hJ.keys_long long hn home'
  · rw [ht.committees.duty, ← x1, ← x3]; exact List.mem_map_of_mem hx
  · rw [kh, ← seat]
    exact store_pairs hG hJ hn home' hl fits (hseat ▸ hkeys ▸ hA)

theorem store_runs {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {r : RunOf G} (hk : r.kind = 1 ∨ r.kind = 4) {dL : Duty G} {tL : MoulinMajority.Task G}
    (hw : r.Writes t.st.committees dL tL) (kind : ∀ S key ρ, tL = .reshare S key ρ → r.kind ≠ 1)
    (hp1 : r.kind = 4 → r.parts.getD 1 [] ≠ [4]) {runs : List (OnlineRun G)}
    (hrun : ∃ e ∈ runs, e.transcript.task = tL) {r0 : Saved} (roster : r0.committee = dL.committee) (origin : r0.origin = r.origin)
    (key : r0.rho = r.rho ∧ r0.t = r.t) :
    (r0.origin = [] → ∀ x ∈ w.committees, x.2 = r0.committee → ∃ e ∈ runs, e.transcript.task = .keygen x.1) ∧
    (r0.origin ≠ [] → ∀ dd, (r.kind = 4 → decodeParts dd = some r.parts) →
      ∃ e ∈ runs, ∃ S key ρ, e.transcript.task = .reshare S key ρ ∧ (∀ j, j ∈ S ↔ w.SignsIn dd j) ∧
        key.rho = r0.rho ∧ key.t = r0.t ∧ (∃ x ∈ w.committees, x.1 = key.committee ∧ ∃ q ∈ decodeParts dd, hashOf X x.2 = q.getD 3 []) ∧
        ∃ x ∈ w.committees, x.1 = ρ ∧ x.2 = r0.committee) := by
  obtain ⟨-, -, home, ⟨x, hx, x1, x2, -⟩, o1, o4⟩ := hw hk
  obtain ⟨e, he, et⟩ := hrun
  have world : ∀ y ∈ t.st.committees, (y.1, y.2.1) ∈ w.committees := fun y hy => ht.committees.world ▸ List.mem_map_of_mem hy
  refine ⟨fun o z hz zr => ⟨e, he, ?_⟩, fun o dd hd => ?_⟩
  · have k1 : r.kind = 1 := hk.resolve_right fun k4 => by have := (o4 k4).1; rw [← origin, o] at this; cases this
    obtain rfl : z = (x.1, x.2.1) := ht.ledger.committeesOnce z hz _ (world x hx) (.inr (by rw [zr, roster, x2]))
    rw [et]
    cases tL with
    | keygen ρ => cases home; rw [x1]
    | batch => cases home
    | reshare S key ρ => exact absurd k1 (kind S key ρ rfl)
  · have k4 : r.kind = 4 := hk.resolve_left fun k1 => o (origin.trans (o1 k1))
    replace hd := hd k4
    obtain ⟨-, S, key0, ρ, rfl, a1, a2, ⟨y, hy, y1, y2⟩, rfl⟩ := o4 k4
    cases home
    refine ⟨e, he, _, key0, _, et, fun j => ?_, a1.trans key.1.symm, a2.trans key.2.symm,
      ⟨_, world y hy, y1, r.parts, hd, by rw [← y2, ht.committees.hashes y hy]⟩, _, world x hx, x1, x2.trans roster.symm⟩
    simp only [Finset.mem_filter, Setup.members, Finset.mem_univ, true_and, List.contains_iff_mem]
    have n4 := hp1 k4
    constructor
    · rintro ⟨a, b⟩
      exact ⟨r.parts, hd, (y.1, y.2.1), world y hy, by rw [← y2, ht.committees.hashes y hy], a.trans y1.symm, by rwa [if_neg n4]⟩
    · rintro ⟨p, hp, z, hz, z1, z2, z3⟩
      obtain rfl : r.parts = p := Option.some_inj.mp (hd.symm.trans hp)
      rw [← ht.committees.world] at hz
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
      obtain rfl : z' = y := ht.committees.inj z' hz' y hy (by rw [ht.committees.hashes z' hz', y2]; exact z1)
      exact ⟨z2.trans y1, by rwa [if_neg n4] at z3⟩

theorem store_made_reshared {r : Rest} {M : ℕ} {d : Drawn} {h : Party G} {y : Handle} {cm pr : Bytes} {n : ℕ} {f : Fault} {c m0 : ℕ}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last} {hist : List Point} {u : Fin 3 → Sixty}
    {q : SignerQ B W} {p : Proc G} {rn : RunOf G} (ha : ReplyAt k N fin out last pq r M d h y cm pr n f c m0 w t hist q p rn)
    {shown : Shown} {s' : St G} {d' : Hosts G} {b' : Lower k last} {pts : List Point} {ch : Chain (DutyQ B W)} {h1 : Host}
    {P : Prg (γ × Here G)} {pp : Paused G γ} {R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop}
    {view : γ → Ending} {dL : Duty G} {tL : MoulinMajority.Task G} {ch0 : Chooser} {key : Bytes}
    (hfr : FrameAt k N fin out last pq (Tables.of k r d) h y cm pr n t u p rn ch h1 c shown s' d' b' pts P pp R view dL tL ch0 key)
    (hk : rn.kind = 1 ∨ rn.kind = 4) {pick : Pick} {feed : Feed} {z : Party G × KeyInfo × Vals}
    (grew : (joined (wireAt k (Tables.of k r d) pick (.reply rn.c cm pr) (t.below.hedged p.hedge (upTo 3 c)).1.1
      ((t.below.hedged p.hedge (upTo 3 c)).1.2.2, (t.below.hedged p.hedge (upTo 3 c)).2) feed).2.1).1.2.2.2.stored =
        z :: (t.below.hedged p.hedge (upTo 3 c)).1.2.2.2.stored)
    {runs : List (OnlineRun G)} (hruns : ∀ e ∈ t.state.runs, ∃ e' ∈ runs, e'.transcript.task = e.transcript.task) {r0 : Saved}
    (roster : r0.committee = dL.committee) (origin : r0.origin = rn.origin)
    (hkey : r0.rho = (rn.heard (Tables.of k r d) cm pr).rho ∧ r0.t = (rn.heard (Tables.of k r d) cm pr).t) :
    (r0.origin = [] → ∀ x ∈ w.committees, x.2 = r0.committee → ∃ e ∈ runs, e.transcript.task = .keygen x.1) ∧
    (r0.origin ≠ [] → ∀ p0 y0 dd, (h, p0, y0, dd) ∈ w.ledger.runs → p0 = (w.started h).1 → y0 = y →
      ∃ e ∈ runs, ∃ S key ρ, e.transcript.task = .reshare S key ρ ∧ (∀ j, j ∈ S ↔ w.SignsIn dd j) ∧
        key.rho = r0.rho ∧ key.t = r0.t ∧
        (∃ x ∈ w.committees, x.1 = key.committee ∧ ∃ q ∈ decodeParts dd, hashOf (Tables.of k r d) x.2 = q.getD 3 []) ∧
        ∃ x ∈ w.committees, x.1 = ρ ∧ x.2 = r0.committee) := by
  obtain ⟨a, ha0, at'⟩ := store_late hfr.joined grew
  obtain ⟨e, he, et⟩ := hruns a ha0
  have same : (rn.heard (Tables.of k r d) cm pr).kind = rn.kind ∧ (rn.heard (Tables.of k r d) cm pr).parts = rn.parts ∧
      (rn.heard (Tables.of k r d) cm pr).origin = rn.origin := by
    unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have kind := (hfr.plan.choose_spec.2 rn _ hfr.plan.choose_spec.1).1
  obtain ⟨made, handed⟩ := store_runs ha.ht (same.1 ▸ hk) (hfr.writes.heard (Tables.of k r d) cm pr)
    (fun S key ρ u => by subst u; rw [same.1]; dsimp only at kind; split at kind <;> omega)
    (fun k4 => by
      rw [same.2.1]; intro e4
      have e3 := ((ha.side.runParts h p ha.hp (y.2, rn) (mem_of_lookup ha.hlk)).2 (same.1 ▸ k4)).1
      rw [e3] at e4; exact absurd e4 (by decide))
    ⟨e, he, et.trans (at'.trans hfr.place.1)⟩ roster (origin.trans same.2.2.symm) hkey
  refine ⟨made, fun o p0 y0 dd hd e1 e2 => handed o dd fun k4 => ?_⟩
  subst e1 e2
  obtain ⟨d0, hd0, dec⟩ := ha.side.log.batch h p ha.hp (y0.2, rn) (mem_of_lookup ha.hlk) (.inr (.inr (same.1 ▸ k4)))
  rw [← ha.hlive.2] at hd0
  rw [ha.side.log.once _ _ _ _ _ hd hd0, same.2.1]; exact dec
end Refine.MoulinMajorityFull
