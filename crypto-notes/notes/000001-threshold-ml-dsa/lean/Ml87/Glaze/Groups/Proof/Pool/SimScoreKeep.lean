import Ml87.Glaze.Groups.Proof.Pool.SimLive
import Ml87.Glaze.Groups.Proof.Pool.SimFrameOwn
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimScoreKeep` for keys on small groups.
/-! # New cells, proofs and trials keep the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν} {B : Order Γ} {id : Sid} {b : ℕ}
  {i : Party Γ.ρ} {p : Seat Γ} {q : Pool Γ}

/-- The cells grow, and new shares belong to the block. -/
def Later (B : Order Γ) (id : Sid) (b : ℕ) (a a' : Cells Γ) : Prop :=
  Grows a.1 a'.1 ∧ Grows (V := fun _ => Party Γ.ρ → Score) a.2 a'.2 ∧ ∀ x, (∀ n : Fin B.K, x ≠ (id, B.number b n)) → a'.2 x = a.2 x
theorem Later.refl (a : Cells Γ) : Later B id b a a := ⟨.refl _, .refl _, fun _ _ => rfl⟩
theorem Later.trans (a a' a'' : Cells Γ) (h : Later B id b a a') (h' : Later B id b a' a'') : Later B id b a a'' :=
  ⟨grows_trans h.1 h'.1, grows_trans h.2.1 h'.2.1, fun x e => (h'.2.2 x e).trans (h.2.2 x e)⟩
theorem Rel.cached (h : Rel C k s t) (sc) : Rel C k s ((t.log, t.st, { t.stand with scores := sc }), t.2) :=
  { h with
    tables := { h.tables with }, parties := { h.parties with }
    pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩ }
theorem Rel.fill_self (h : Rel C k s t) : fill s.2 (t.table, s.coin.real) = s.2 := fill_congr h.tables.hash h.tables.ora
/-- The tables of the oracles grow. -/
theorem Rel.filled (h : Rel C k s t) {T} (g : Grows t.table T) : Rel C k (s.1, fill s.2 (T, s.coin.real)) (t.1, t.cfg, T) :=
  { h with
    tables := { h.tables with
      hash _ := rfl
      ora _ := rfl
      pool := h.tables.pool.trans (funext fun y => by cases y <;> rfl)
      tr x hx := let ⟨o, ho, e⟩ := h.tables.tr x hx; ⟨o, g (.inl _) o ((h.tables.hash _).trans ho), e⟩ }
    seats := { h.seats with sat i id p hp := { h.seats.sat i id p hp with } }
    parties := { h.parties with }
    pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩ }
section
variable {c L u τ w} (a : Live C s t i id p c L u q τ w)
include a
theorem Live.place_self : place t.cfg.shared id q (moved C s.up id p.set) (t.table, s.coin.real) = (t.cfg.shared, t.table) := by
  simp only [place, ← a.ready.set, ← a.pooled.shares]
  rw [← a.pool, update_eq_self]
/-- Shares of the block are drawn. -/
theorem Live.cells (h : Rel C k s t) (hb : b < p.order.blocks) {z : Cells Γ} (le : Later p.order id b (t.table, s.coin.real) z) :
    Rel C k (s.1, fill s.2 z) (t.1, { t.cfg with shared := (place t.cfg.shared id q (moved C s.up id p.set) z).1 }, z.1) :=
  have h := h.filled le.1
  have grow {x} (e : s.coin.real x ≠ none) : z.2 x ≠ none := (le.2.1.eq e).trans_ne e
  { h with
    tables := { h.tables with }
    seats := { h.seats with
      sat i id p hp := { h.seats.sat i id p hp with }
      drawn id' m := ⟨fun e => by
        by_cases e' : ∃ n : Fin p.order.K, (id', m) = (id, p.order.number b n)
        · obtain ⟨n, e'⟩ := e'; cases e'
          exact ⟨c, a.ready.coins, a.shares.trans_ne nofun, by rw [a.ready.order]; exact num_lt p.order hb n.2⟩
        · exact (h.seats.drawn id' m).1 ((le.2.2 _ (not_exists.1 e')).symm.trans_ne e), (h.seats.drawn id' m).2⟩
      ledger i hi id' H hH := (h.seats.ledger i hi id' H hH).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1,
        fun b' e => let x := a.2.2.2.2.2.2.2 b' e; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun _ _ _ e n hn => (x.2.2.2.2.1 _ _ _ e n hn).imp_right grow,
          fun _ _ _ _ _ e => (x.2.2.2.2.2 _ _ _ _ _ e).imp_right grow⟩⟩ }
    parties := { h.parties with }
    pools := h.pools.put a.pool rfl rfl (fun c' hc P => ⟨c', hc, { P with shares m := by rw [Option.mem_unique hc a.ready.coins, a.ready.set]; rfl }⟩)
      fun id' e q c hc P => ⟨c, hc, { P with shares m := (P.shares m).trans (congrArg _ (le.2.2 _ fun n e' => e (Prod.mk.inj e').1).symm) }⟩ }
end
/-- The game with another state of one pool of the check. -/
def Game₁.put (g : Game₁ Γ) (id : Sid) (q : Pool Γ) : Game₁ Γ := ({ g.1 with shared := update g.1.shared id (some q) }, g.2)
theorem Game₁.put_self {g : Game₁ Γ} (hq : g.1.shared id = some q) : g.put id q = g := by rw [Game₁.put, ← hq, update_eq_self]
theorem Game₁.put_shared {g : Game₁ Γ} (q : Pool Γ) : (g.put id q).1.shared id = some q := update_self ..
/-- The check takes more proofs. -/
theorem Rel.proved (h : Rel C k s t) (hq : t.cfg.shared id = some q) {pr} (grow : ∀ x, q.proved x ≠ none → pr x ≠ none) :
    Rel C k s (t.1, t.2.put id { q with proved := pr }) :=
  { h with
    tables := { h.tables with }, parties := { h.parties with }
    pools := h.pools.put hq rfl rfl (fun c hc P => ⟨c, hc, { P with proved l p hp one b d hd x e := grow _ (P.proved l p hp one b d hd x e) }⟩)
      fun _ _ _ c hc P => ⟨c, hc, { P with }⟩ }
abbrev Below.setProved (b : Below Γ) (P : Node Γ × Shown → Option ℤ) : Below Γ := (b.1, { b.2.1 with board.proved := P }, b.2.2)
/-- An honest proof that the check took enters the board on both sides. -/
theorem Rel.noted (h : Rel C k s t) (hi : i ∉ C) (hq : t.cfg.shared id = some q) {d x} (e : q.proved ⟨x.n, i, x.ct, x.pick, x.o, x.link⟩ ≠ none) :
    Rel C k (s.1, s.2.setProved (update s.up.board.proved ((id, i, d), x) (some 0)))
      ((t.log, t.st, { t.stand with ideal := (t.stand.ideal.1, { t.stand.ideal.2 with proved := update t.stand.ideal.2.proved ((id, i, d), x) (some 0) }) }), t.2) :=
  { h with
    logs := { h.logs with }
    tables := { h.tables with ideal := by rw [h.tables.ideal] }
    seats := { h.seats with
      sat i id p hp := { h.seats.sat i id p hp with }
      secrets := { h.seats.secrets with }
      board := ⟨fun r y v e hC => h.seats.board.blocks r y v ((update_of_ne (by rintro ⟨⟩; exact hi hC) ..).symm.trans e) hC, h.seats.board.keys⟩ }
    parties := { h.parties with }
    pools := ⟨h.pools.absent, fun id' q' hq' => (h.pools.present id' q' hq').imp fun _ a => ⟨a.1, { a.2 with
      proved l p hp one b d' hd y hy := by
        by_cases e' : ((id', l, b, d'), y) = ((id, i, d), x)
        · cases e'; exact Option.mem_unique hq hq' ▸ e
        · exact a.2.proved l p hp one b d' hd y fun c => hy ((update_of_ne e' ..).trans c) }⟩⟩ }
/-- A seat keeps another trial. -/
theorem Rel.trial (h : Rel C k s t) (hp : s.up.seats i id = some p) (x : Trial) :
    Rel C k (s.1, s.hash, s.up.sit i id { p with trial := x }, s.2.2.2)
      ((t.log, update t.st i ((t.st i).1, update (t.st i).2 id (some { roundOf C s i id p with trial := x })), t.stand), t.2) := by
  have S := h.seats
  set u := s.up.sit i id { p with trial := x }
  let f (l id') (r : Seat Γ) : Seat Γ := { r with trial := if l = i ∧ id' = id then x else r.trial }
  have e (l id') : u.seats l id' = (s.up.seats l id').map (f l id') := by
    by_cases c : l = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := c; simp only [u, sit_self, hp, Option.map_some, f, and_self, if_true]
    · rw [sit_other fun a b => c ⟨a, b⟩]; simp only [f, if_neg c]; exact Option.map_id'.symm
  have back {l id' r} (hr : r ∈ u.seats l id') : ∃ r' ∈ s.up.seats l id', r = f l id' r' := by
    rw [e] at hr; obtain ⟨r', a, b⟩ := Option.map_eq_some_iff.1 hr; exact ⟨r', a, b.symm⟩
  have forth {l id' r} (hr : r ∈ s.up.seats l id') : f l id' r ∈ u.seats l id' := by rw [e, Option.mem_def.1 hr]; rfl
  have ex {l id'} (P : Seat Γ → Prop) (hP : ∀ r, P (f l id' r) ↔ P r) : (∃ r ∈ u.seats l id', P r) ↔ ∃ r ∈ s.up.seats l id', P r :=
    ⟨fun ⟨_, a, b⟩ => by obtain ⟨r, a', rfl⟩ := back a; exact ⟨r, a', (hP r).1 b⟩, fun ⟨r, a, b⟩ => ⟨_, forth a, (hP r).2 b⟩⟩
  have nil (l id') : u.seats l id' = none ↔ s.up.seats l id' = none := by rw [e, Option.map_eq_none_iff]
  have known : u.known = s.up.known := by funext id' l; rw [Up.known, Up.known, e]; cases s.up.seats l id' <;> rfl
  have mov : moved C u = moved C s.up := by funext id' S n l; simp only [moved, known]
  refine ⟨h.log, { h.logs with }, { h.tables with }, { S with
      sat := ?_, same := ?_, secrets := ⟨?_, ?_, S.secrets.unique, ?_, ?_⟩, cells := ?_, taken := ?_, lists := ?_, ledger := ?_, entered := ?_ },
    { h.parties with stand := ?_, key := h.parties.key }, ⟨?_, ?_⟩, h.good⟩
  · intro l id' _ h₀; obtain ⟨r, hr, rfl⟩ := back h₀; exact { S.sat l id' r hr with }
  · intro l m id' _ h₀ _ h₁; obtain ⟨r, hr, rfl⟩ := back h₀; obtain ⟨r', hr', rfl⟩ := back h₁; exact S.same l m id' r hr r' hr'
  · exact fun id' l => ⟨(S.secrets.names id' l).1.trans (ex _ fun _ => .rfl).symm, fun _ h₀ => by
      obtain ⟨r, hr, rfl⟩ := back h₀; exact (S.secrets.names id' l).2 r hr⟩
  · exact fun z hz => (S.secrets.seen z hz).imp_right (ex _ fun _ => .rfl).2
  · intro l id' _ h₀; obtain ⟨r, hr, rfl⟩ := back h₀; exact S.secrets.accepted l id' r hr
  · intro l id' _ h₀; obtain ⟨r, hr, rfl⟩ := back h₀
    exact fun a b => S.secrets.stuck l id' r hr a fun m hm => (ex _ fun _ => .rfl).1 (b m hm)
  · refine fun l id' => ⟨(S.cells l id').1.trans (ex _ fun _ => .rfl).symm, (S.cells l id').2.1.trans (ex _ fun _ => .rfl).symm, (S.cells l id').2.2.trans ?_⟩
    show _ = (u.seats l id').bind _
    rw [e]; cases s.up.seats l id' <;> rfl
  · exact fun id' c hc => ⟨(S.taken id' c hc).1, fun l hl a => (S.taken id' c hc).2.1 l hl ((nil ..).1 a), (S.taken id' c hc).2.2⟩
  · exact fun id' => ⟨(S.lists id').1, fun L hL => ((S.lists id').2 L hL).imp fun c a => ⟨a.1, fun l hl => (ex _ fun _ => .rfl).2 (a.2.1 l hl), a.2.2⟩⟩
  · exact fun l hl id' g hg => (ex _ fun _ => .rfl).2 (S.ledger l hl id' g hg)
  · intro l id' _ h₀; obtain ⟨r, hr, rfl⟩ := back h₀; exact S.entered l id' r hr
  · intro l hl
    have := h.parties.stand l hl
    show update t.st i _ l = (_, fun id' => (u.seats l id').map _)
    by_cases c : l = i
    · subst c
      refine (update_self ..).trans (Prod.ext (by rw [this]) (funext fun id' => ?_))
      by_cases c : id' = id
      · subst c; simp only [update_self, u, sit_self]; rfl
      · simp only [update_of_ne c, u, sit_pool _ _ _ _ c, this]; rfl
    · rw [update_of_ne c, this]; simp only [u, sit_party _ _ _ _ c]; rfl
  · exact fun id' => (h.pools.absent id').trans (forall_congr' fun l => (nil ..).symm)
  · refine fun id' q hq => (h.pools.present id' q hq).imp fun c a => ⟨a.1, { a.2 with
      order := ⟨a.2.order.1, fun l _ h₀ => ?_⟩, joined l := (a.2.joined l).trans (nil ..).not.symm, honest l hl := (a.2.honest l hl).trans ?_
      tossed := known ▸ a.2.tossed, shares := mov ▸ a.2.shares, links := ⟨a.2.links.1, fun v hv => (a.2.links.2 v hv).imp fun w b => ⟨b.1, fun l _ h₀ => ?_⟩⟩
      proved l _ h₀ := ?_ }⟩
    · obtain ⟨r, hr, rfl⟩ := back h₀; exact a.2.order.2 l r hr
    · show _ = (u.seats l id').bind _
      rw [e]; cases s.up.seats l id' <;> rfl
    · obtain ⟨r, hr, rfl⟩ := back h₀; exact b.2 l r hr
    · obtain ⟨r, hr, rfl⟩ := back h₀; exact a.2.proved l r hr

end Glaze.Game.Joined.Hybrid
