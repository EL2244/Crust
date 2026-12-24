import Refine.Nunatak.Proof.Total.Calls
import Refine.Nunatak.Proof.Total.Reads
import Refine.Nunatak.Proof.Game.Call
/-! # Every call returns -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire
open nunatak (Abort)

section Mac
variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {N : Notes} {st : MState}
/-- The relation does not read the MAC. -/
theorem Tracks.mac (h : Tracks O K p x N st) (m : Mac) : Tracks { O with mac := m } K p x N st := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩, s⟩ := h
  refine ⟨⟨a₁, a₂, a₃, a₄, fun b hb => ?_, fun k hk => ?_, fun t k hk => ?_, ?_⟩, s⟩
  · obtain ⟨B, e, i, h⟩ := a₅ b hb; exact ⟨B, e, i, h.roles, h.tags, h.key, h.link⟩
  · obtain ⟨B, e, i, h⟩ := a₆ k hk; exact ⟨B, e, i, h.roles, h.pieces, h.rounding⟩
  · obtain ⟨b, hb, r, hr, e, h⟩ := a₇ t k hk
    exact ⟨b, hb, r, hr, e, fun i hi => have h := h i hi; ⟨h.pieces, h.eta, h.key, h.masked, h.tags⟩⟩
  · revert a₈
    cases x.signing <;> cases (N.party p).session <;> try exact id
    exact fun h => ⟨h.notes, h.key, h.batches, h.steps⟩
/-- Nor the approvals. -/
theorem Tracks.approvals (h : Tracks O K p x N st) (l) : Tracks O K p x { N with approvals := l } st := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩, s⟩ := h
  refine ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, ?_⟩, s⟩
  revert a₈
  dsimp only
  cases x.signing <;> cases (N.party p).session <;> try exact id
  exact fun h => ⟨h.notes, h.key, h.batches, h.steps⟩
end Mac
theorem oracles_allowed {X₀ X : nunatak.Ext} (a : SameSeeds X₀ X) :
    @oraclesOf X = { @oraclesOf X₀ with mac := (@oraclesOf X).mac } := by
  obtain ⟨-, b, c, d, e, f, g, h, i⟩ := a
  simp only [oraclesOf, nunatak.hash.nonce_piece, nunatak.hash.attempt_piece, nunatak.hash.eta, nunatak.hash.eta_key,
    nunatak.hash.tag_masks, nunatak.hash.chi, nunatak.hash.key_masks, nunatak.hash.online_mac_key, b, c, d, e, f, g, h, i]
theorem Good.move {C : Calling} {X Y : nunatak.Ext} (a : C.Signs X) (b : C.Signs Y) {Live x} (G : @Good X Live x) :
    @Good Y Live x := by
  obtain ⟨S, ⟨K, p, N, st, T, o⟩, w⟩ := G
  rw [oracles_allowed a.2] at T
  exact ⟨S, ⟨K, p, N, st, by rw [oracles_allowed b.2]; exact T.mac _, o⟩, w⟩

section Signing
variable [nunatak.Ext] {Now : nunatak.engine.Plan → Prop} {Live : nunatak.engine.Plan → Sid64 → nunatak.engine.Signer → Prop}
  {x x' : nunatak.party.Party} {K : Keys} {p : Party} {N : Notes} {st : MState}
/-- The names stay. -/
def Fixed (M : Names) (N : Notes) (_ : ℕ) : Prop := N.names = M
theorem fixed_plain {M} (w) : Code.Plain w (Fixed M) := ⟨fun _ _ _ t i => t.names.1.trans i, fun _ _ _ _ => id⟩
theorem fixed_pays {M} : Code.Pays false (Fixed M) := fun _ _ _ _ _ i => ⟨Nat.zero_le _, i⟩
theorem fixed_forgets {M} : Code.Forgets (Fixed M) := fun _ _ _ i => i
/-- A call of signing keeps the invariant. -/
theorem Good.signing {α β : Type} {S} (T : Tracks oraclesOf K p x N st) (o : Own N.names ∧ N.names.batches = S)
    (G : x.seen.val.Nodup ∧ (∀ s ∈ S, s ∈ x.seen.val.map fun a => bytes a.val) ∧ Working Live S x)
    {prog : Run β} (k : Code.Keeps false (Fixed N.names) (Fixed N.names) prog) {rel : α → β → Prop} {r more} (s : Same x x')
    (w : x'.preparing = x.preparing ∨ x'.preparing = none) (F : Follows oraclesOf K p prog N st rel r x' more) :
    Good Live x' := by
  obtain ⟨e, N', st', Y, -, T', -⟩ := F
  have f := Code.leaves_serve (k N 0 rfl).leaves (alone K) st
  unfold Yields at Y
  rw [Y] at f
  have f : N'.names = N.names := f
  have num : x'.number = x.number := UScalar.eq_of_val_eq (T'.1.number.trans T.1.number.symm)
  have tr : x'.public.tr = x.public.tr :=
    Std.Array.ext _ _ (bytes_injective (T'.1.key.1.2.1.2.2.2.2.trans T.1.key.1.2.1.2.2.2.2.symm))
  refine ⟨S, ⟨K, p, N', st', T', f ▸ o⟩, s.2.2.2 ▸ G.1, s.2.2.2 ▸ G.2.1, ?_⟩
  have g := G.2.2
  unfold Working at g ⊢
  rcases w with w | w <;> rw [w]
  swap; trivial
  rw [num, tr, s.2.2.2]
  exact g
variable (W : Words64) (D : Defined) (G : Good Live x)
include W D G
theorem abandon_good : nunatak.party.Party.abandon x ⦃ x' => Good Live x' ⦄ := by
  obtain ⟨S, ⟨K, p, N, st, T, o⟩, g⟩ := G
  exact spec_mono (((parties W _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).abandon) fun x' ⟨s, w, F⟩ =>
    .signing T o g ((fixed_plain (p, 0)).abandon p fixed_forgets) s (.inr w) F
theorem discard_good (roles) : nunatak.party.Party.discard x roles ⦃ x' => Good Live x' ⦄ := by
  obtain ⟨S, ⟨K, p, N, st, T, o⟩, g⟩ := G
  exact spec_mono (((parties W _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).discard roles) fun x' ⟨s, w, F⟩ =>
    .signing T o g ((fixed_plain (p, 0)).discard p fixed_forgets roles) s
      (by split at w; exacts [.inr w, .inl w]) F
theorem sign_good (roles) (ctx msg : Slice U8) (width) (h : msg.val.length < 2 ^ 29) :
    nunatak.party.Party.sign x roles ctx msg width ⦃ _ x' => Good Live x' ⦄ := by
  obtain ⟨S, ⟨K, p, N, st, T, o⟩, g⟩ := G
  exact spec_mono (((parties W _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).sign roles ctx msg width h)
    fun ⟨_, x'⟩ ⟨s, w, F⟩ => .signing T o g ((fixed_plain (p, 0)).sign _ p fixed_pays _ _ _ _) s (.inl w) F
theorem signing_good (reply) (h : Short reply) :
    nunatak.party.Party.impl.signing x reply ⦃ _ x' => Good Live x' ⦄ := by
  obtain ⟨S, ⟨K, p, N, st, T, o⟩, g⟩ := G
  exact spec_mono (((parties W _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).signing reply (h.trans (by norm_num)))
    fun ⟨_, x'⟩ ⟨s, w, F⟩ => .signing T o g ((fixed_plain (p, 0)).signing _ _ p fixed_pays fixed_forgets _) s (.inl w) F
theorem cosign_good (a : nunatak.party.Approval) (incoming) (h : Short incoming) (ha : a.formatted.val.length < 2 ^ 30) :
    nunatak.party.Party.cosign x a incoming ⦃ _ x' _ => Good Live x' ⦄ := by
  obtain ⟨S, ⟨K, p, N, st, T, o⟩, g⟩ := G
  have T' := T.approvals fun _ => [((bytes a.formatted.val, a.roles), a.released)]
  have C := (parties W _ K p (runs_of_defined D)).2 ⟨0, false⟩ x _ st T'
  rw [C.cosignForgets]
  refine spec_bind (C.cosign 0 a incoming (h.trans (by norm_num)) ha rfl) fun ⟨_, x₁, _⟩ ⟨s, w, _, F⟩ => ?_
  obtain ⟨S₁, ⟨K₁, p₁, N₁, st₁, T₁, o₁⟩, g₁⟩ := Good.signing T' o g
    (Code.Plain.cosignFrame _ _ p fixed_pays 0 _ _ _ _ (fixed_plain (p, 0))) s (.inl w) F
  refine spec_bind ((parties W _ K₁ p₁ (runs_of_defined D)).2 ⟨0, false⟩ x₁ N₁ st₁ T₁).forget fun x₂ ⟨s₂, w₂, F₂⟩ => ?_
  exact (spec_ok _).2 (.signing T₁ o₁ g₁ (Code.Keeps.modify fun N k i => fixed_forgets N k p₁ i) s₂ (.inl w₂) F₂)
theorem total_of_good (E : EngineOk Now Live) (hn : Room x) {P : Prop} (now : P → ∀ y ∈ x.preparing, Now (planIn y)) : Total P x := by
  have ⟨S, ⟨K, p, N, st, T, o⟩, g⟩ := G
  have l := T.1.base.marks.length
  have c := T.2.counts
  have r : x.seen.val.length < 2 ^ 20 := hn
  have run (plan s) (e : x.preparing = some (.Running plan s)) : x.seen.val.getLast? = some s.sid := by
    have w := g.2.2
    simp only [Working, e] at w
    obtain ⟨-, -, sid, a, b, -⟩ := w
    rw [b, E.named _ _ _ a]
  exact ⟨⟨_, K, p, N, st, runs_of_defined D, T⟩, ⟨g.1, run⟩, ⟨rfl, rfl, rfl, fun _ => rfl⟩, returns_of (abandon_good W D G),
    fun roles => returns_of (discard_good W D G roles),
    ready_total G, returns_of (store_returns x W (T.1.base.ranges T.2) (by omega) (by omega) (by omega) (by omega)),
    plan_total G, awaits_total E G,
    fun plan seed clock => spec_mono (begin_total W D E G plan seed clock) fun _ h => h.1,
    fun roles msg seed clock s => spec_mono (join_total W D E G roles msg seed clock s) fun _ h => h.1,
    fun n2 => spec_mono (ask_total W D E G n2) fun _ h => h.1, deal_total W D E G,
    fun h reply s => spec_mono (dealt_total W D E G hn (now h) reply s) fun _ h => h.1,
    fun h msg s => spec_mono (exchange_total W D E G hn (now h) msg s) fun _ h => h.1,
    fun roles ctx msg h => returns_of (((parties W _ K p (runs_of_defined D)).2 ⟨0, false⟩ x N st T).approve roles ctx msg h),
    fun roles ctx msg width h => returns_of (sign_good W D G roles ctx msg width h),
    fun reply h => returns_of (signing_good W D G reply h), fun a y h ha => returns_of (cosign_good W D G a y h ha)⟩
end Signing

theorem of_spec {α : Type} {f : Result α} {P : α → Prop} (h : f ⦃ r => P r ⦄) {a} (e : f = ok a) : P a := by
  rw [e] at h; exact (spec_ok _).1 h
theorem good_new [nunatak.Ext] {Live} (D : Defined) {number pair s1 s2 pk t0 x} (k : KeyOk number pair s1 s2 pk t0)
    (e : nunatak.party.Party.new number pair s1 s2 pk t0 = ok (some x)) (salts sealed) :
    Good Live x ∧ Good Live { x with secret := { x.secret with salts := salts }, «seal» := sealed } := by
  obtain ⟨K, p, a, b, c, d, f⟩ := k
  obtain ⟨T, -, u, v⟩ := (of_spec ((begins oraclesOf K p).new number pair s1 s2 pk t0 Code.noNotes _ a b c d f rfl rfl rfl) e).2 x rfl
  have s := T.1.session
  have o : Own Code.noNotes.names ∧ Code.noNotes.names.batches = [] := ⟨by simp [Own, Code.noNotes], rfl⟩
  refine ⟨⟨[], ⟨K, p, _, _, T, o⟩, by simp [v], by simp, by simp [Working, u]⟩,
    ⟨[], ⟨K, p, _, _, ⟨⟨T.1.number, T.1.pieces, T.1.key, T.1.marks, T.1.batches, T.1.nonces, T.1.attempts, ?_⟩, T.2⟩, o⟩,
      by simp [v], by simp, by simp [Working, u]⟩⟩
  revert s
  cases x.signing <;> exact id
/-- The claim, from the engine's contract. -/
theorem totals_of (H : Words64 → ∀ C : Calling, ∃ Live, ∀ X, C.Signs X → @EngineOk X (fun p => SameHashes (C.batch p) X) Live) : Totals := fun W => by
  refine ⟨fun _ _ _ _ _ _ => returns_of (new_returns ..), fun s => ?_, fun C x R hn X A => ?_⟩
  · obtain ⟨o, e⟩ := returns_of (new_returns s.party s.keys s.s1 s.s2 s.pk s.t0)
    rw [from_share_eq, e]; exact ⟨_, bind_tc_ok ..⟩
  obtain ⟨Live, E⟩ := H W C
  refine total_of_good W A.1 ?_ (E X A) hn fun h => h.2
  clear hn
  induction R with
  | new k e => exact (good_new A.1 k e default default).1
  | @share s x k e =>
    obtain ⟨o, e'⟩ := returns_of (new_returns s.party s.keys s.s1 s.s2 s.pk s.t0)
    rw [from_share_eq, e', bind_tc_ok] at e
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 (Result.ok_injective e)
    exact (good_new A.1 k e' _ _).2
  | abandon _ e ih => exact of_spec (abandon_good W A.1 ih) e
  | discard _ e ih => exact of_spec (discard_good W A.1 ih _) e
  | begin B _ e ih => exact .move B A (of_spec (begin_total W B.1 (E _ B) (ih.move A B) _ _ _) e).2
  | ask B _ e ih => exact .move B A (of_spec (ask_total W B.1 (E _ B) (ih.move A B) _) e).2
  | dealt B _ r s e ih => exact .move B.1 A (of_spec (dealt_total W B.1.1 (E _ B.1) (ih.move A B.1) r B.2 _ s) e).2
  | join B _ s e ih => exact .move B A (of_spec (join_total W B.1 (E _ B) (ih.move A B) _ _ _ _ s) e).2
  | exchange B _ r s e ih => exact .move B.1 A (of_spec (exchange_total W B.1.1 (E _ B.1) (ih.move A B.1) r B.2 _ s) e).2
  | sign B _ s e ih => exact .move B A (of_spec (sign_good W B.1 (ih.move A B) _ _ _ _ s) e)
  | signing B _ s e ih => exact .move B A (of_spec (signing_good W B.1 (ih.move A B) _ s) e)
  | cosign B _ s s' e ih => exact .move B A (of_spec (cosign_good W B.1 (ih.move A B) _ _ s s') e)

end Refine.Nunatak
