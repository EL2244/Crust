import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTied
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreLens
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMoves
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Numbers
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMore
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lockAt answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ}
/-- Each entry of l is an entry of l'. -/
abbrev Extends {A C : Type} [BEq A] (l l' : List (A × C)) : Prop := OnBytes.Core.Both.Grows l l'

/-! ## The logs grow -/
/-- The fields of the service that a step changes. -/
structure Notes (G : Setup) where
  (seen : Seen G) (sends : Sends' G) (kept : List ((Party G × Party G × Ct) × (ℕ ⊕ Bytes))) (ring : Adaptive.OnBytes.Ring G) (named : List (Named G))
  (names truth : List ((Dig × Party G × Party G) × Option (Handle G))) (offs : List (Dig × (Party G × Party G) × Option (Handle G)))
  (asked : List (Party G × Source × Dig)) (sources : List (Party G × Source)) (kinds : List (Dig × Bool)) (rks : List (Dig × Dig)) (roles : List (Dig × Finset (Party G)))
abbrev notes (s : Mid G) : Notes G := ⟨s.seen, s.sends, s.kept, s.ring, s.named, s.names, s.truth, s.offs, s.asked, s.vault.sources, s.kinds, s.rks, s.roles⟩
abbrev noted (s : Mid G) (N : Notes G) : Mid G := { s with
  seen := N.seen, sends := N.sends, kept := N.kept, ring := N.ring, named := N.named, names := N.names, truth := N.truth, offs := N.offs, asked := N.asked
  vault := { s.vault with sources := N.sources }, kinds := N.kinds, rks := N.rks, roles := N.roles }
/-- Only the log of hashes grows. -/
abbrev hashed (s : Mid G) (new : Seen G) : Notes G := { notes s with seen := new ++ s.seen }
def Later (L L' : Log (layered W)) : Prop := L.events <:+ L'.events ∧ ∀ j, L'.Corrupt j → L.Corrupt j
theorem Later.refl (L : Log (layered W)) : Later L L := ⟨List.suffix_refl _, fun _ => id⟩
theorem later_step (L : Log (layered W)) (x y n) : Later L (L.add (.step i run x y n)) :=
  ⟨List.suffix_cons .., fun _ u => (List.mem_cons.1 u).resolve_left nofun⟩
theorem Later.ages {L L' : Log (layered W)} (h : Later L L') (j rid) : ages L j rid <:+ ages L' j rid := h.1.filterMap _
theorem Later.stored {L L' : Log (layered W)} (h : Later L L') {key} (u : Stored L key) : Stored L' key :=
  let ⟨i, r, x, y, n, a, b⟩ := u; ⟨i, r, x, y, n, h.1.subset a, b⟩
theorem Later.ran {L L' : Log (layered W)} (h : Later L L') {t rid} (u : Ran L t rid) : Ran L' t rid :=
  let ⟨i, r, x, y, n, o, a, b⟩ := u; ⟨i, r, x, y, n, o, h.1.subset a, b⟩
theorem ages_step (L : Log (layered W)) (x wd c t rid n st) {nm tu} : ages (L.add (.step i run x ⟨wd, c, some (t, rid, n), st, nm, tu⟩ [])) i rid = n :: ages L i rid := by
  simp only [ages, Log.add, List.filterMap_cons, and_self, if_true]
theorem fit_of_ok (hG : G.Ok) : G.Fit :=
  ⟨hG.1, fun ρ => ⟨(hG.2 ρ).1, by simp [Setup.corrupt, Bad.mem], (hG.2 ρ).2.2⟩⟩
/-- The lens fits after hashes are added, since an identifier with a role has its task in the log. -/
theorem Fits.hashed {g : Fix G} {s : Mid G} {K new} (h : Fits W g s K) (r : ∀ y ∈ s.roles, ∃ t nonces, (.inl (.rid t nonces), y.1) ∈ s.seen ∧ y.2 = t.receivers)
    (A : Seen.Apart (new ++ s.seen)) : Fits W g (noted s (hashed s new)) K := by
  refine ⟨fun i j o R u x p r => ?_, h.true, h.off, fun i j o rid R x op n ro ⟨t, c, a, b⟩ m => ?_, h.ref, h.zero⟩
  · rw [using_eq x, val_congr (c' := (noted s (Core.hashed s new)).toChest) (c := s.toChest) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩]; exact h.val x p r
  · obtain ⟨t', c', a', -⟩ := r _ (OnBytes.Core.lookup_mem ro)
    obtain ⟨rfl, rfl⟩ := Hashed.rid.inj (A.eq a (List.mem_append_right _ a'))
    have := h.opened i j o rid R x op n ro ⟨t, c, a', b⟩ m
    simp only [flowAt, padded_eq x, padded_eq (c := s.toChest) x, pad_congr (c' := (noted s (Core.hashed s new)).toChest) (c := s.toChest) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩] at this ⊢
    exact this
namespace Both
/-- The logs grow, and the desks change. -/
def ext (w : Both W) (N : Notes G) (L : Log (layered W)) (dS dB : Party G → Desk G) : Both W := { w with
  S := ⟨L, dS⟩, s := noted w.s N, B := { w.B with log := L, desk := dB, chest := (noted w.s N).toChest } }
structure Wider (w : Both W) (N : Notes G) (L : Log (layered W)) (dS : Party G → Desk G) : Prop where
  (seen : w.s.seen ⊆ N.seen) (sends : w.s.sends ⊆ N.sends) (truth : Extends w.s.truth N.truth) (offs : w.s.offs ⊆ N.offs)
  off : ∀ (k : Dig × Party G × Party G) h, (k.1, k.2, h) ∈ w.s.offs → w.s.truth.lookup k ≠ some h → N.truth.lookup k ≠ some h
  (later : Later w.S.log L) (recs : ∀ j, (w.S.desk j).named <+: (dS j).named) (apart : N.seen.Apart) (true : True' w.g N.seen N.sends)
  (names : Extends w.s.names N.names) (named : w.s.named <+: N.named) (rks : w.s.rks ⊆ N.rks) (made : w.s.ring.made ⊆ N.ring.made) (tried : w.s.ring.tried ⊆ N.ring.tried)
  cold : ∀ i j o rid, Entered w.s.toChest i j o → Opened w.s.vault.fallen (pairOf i j) → (noted w.s N).toChest.Noted i j o rid → w.s.toChest.Noted i j o rid
  (fits : Fits W w.g (noted w.s N) w.K) (sources : ∀ i s y, (.inr (.inl (i, s)), y) ∈ N.seen → (i, s) ∈ N.sources)
  fresh : ∀ k, (N.names.lookup k).isSome → (w.s.names.lookup k).isSome ∨ ¬ Opened w.s.vault.fallen k.2
  roles : Extends w.s.roles N.roles
theorem Inv.mono {m'} (h : w.Inv m) (u : m' ≤ m) : w.Inv m' :=
  { h with static := { h.static with room := by have := h.static.room; have := Nat.mul_le_mul_left (min G.n 256) u; omega } }
/-- Only hashes are added, none of them a nonce, and the records stay. -/
theorem Inv.wider (h : w.Inv m) {new L} {dS : Party G → Desk G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (l : Later w.S.log L)
    (r : ∀ j, (w.S.desk j).named <+: (dS j).named) (no : ∀ y v, (.inr (.inl y), v) ∉ new) : w.Wider (hashed w.s new) L dS :=
  ⟨List.subset_append_right .., fun _ => id, fun _ _ => id, fun _ => id, fun _ _ _ => id, l, r, A,
    ⟨fun a u => (List.mem_append.1 u).elim (tr.1 a) (h.static.seen.1 a), h.static.seen.2⟩, fun _ _ => id, List.prefix_refl _, fun _ => id, fun _ => id, fun _ => id,
    fun _ _ _ _ _ _ => id, h.static.fits.hashed h.names.roles A,
    fun i s y u => h.static.sources i s y ((List.mem_append.1 u).resolve_left (no _ _)), fun _ => .inl, fun _ _ => id⟩
section
variable {N : Notes G} {L : Log (layered W)} {dS dB : Party G → Desk G} {j : Party G} {o o' : Origin G}
  {v v₀ th rid : Dig} {H H' : Path G} (V : w.Wider N L dS)
include V
theorem entered_ext {k κ} (h : Entered w.s.toChest j k κ) : Entered (noted w.s N).toChest j k κ := fun x u => let ⟨z, a, b⟩ := h x u; ⟨z, V.named.subset a, b⟩
theorem noted_ext {k κ} (h : w.s.toChest.Noted j k κ rid) : (noted w.s N).toChest.Noted j k κ rid :=
  ⟨h.1.imp (V.truth _ _) (V.offs ·), fun x u => by
    obtain ⟨z, a, b⟩ := h.2 x u
    obtain ⟨r, e⟩ := V.named
    exact ⟨z, by show N.named.find? _ = some z; rw [← e, List.find?_append, show w.s.named.find? _ = some z from a]; rfl, b⟩⟩
theorem Flagged.ext (h : w.Flagged o) : (w.ext N L dS dB).Flagged o := fun k => by
  obtain ⟨a, b⟩ := h k
  refine ⟨entered_ext V a, ?_⟩
  by_cases c : isBatch o.t
  · rw [if_pos c] at b ⊢
    exact ⟨b.1, b.2.1.imp_left fun u => let ⟨x, e⟩ := Option.isSome_iff_exists.1 u; Option.isSome_iff_exists.2 ⟨x, V.names _ _ e⟩, V.rks b.2.2⟩
  rw [if_neg c] at b ⊢
  refine ⟨⟨V.roles _ _ b.1.1, b.1.2.mono V.seen⟩, ?_⟩
  replace b := b.2
  by_cases n : w.s.toChest.Noted o.x.i k (o.ring k) o.x.rid
  · rw [if_pos n] at b
    rw [if_pos (by exact noted_ext V n)]
    exact b.trans ⟨V.truth _ _, fun u => by_contra fun x => V.off (_, _) _ (n.1.resolve_left x) x u⟩
  · rw [if_neg n] at b
    rw [if_neg (by exact fun u => n (V.cold _ _ _ _ a b.2.1 u))]; exact ⟨b.1, b.2.1, V.rks b.2.2⟩
theorem holds_ext {t p y} (h : heldIn W (w.S.desk j).named j t p = some y) : heldIn W (dS j).named j t p = some y := by
  obtain ⟨r, e⟩ := V.recs j; rw [← e]; exact heldIn_append h r
theorem At.ext (h : w.At j o v H) : (w.ext N L dS dB).At j o v H :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, let ⟨κ, a, b⟩ := h.2.2.2.2.1; ⟨κ, holds_ext V a, b.mono V.seen V.sends⟩, h.2.2.2.2.2.ext V⟩
theorem Aged.ext {n} (h : w.Aged j rid n) : (w.ext N L dS dB).Aged j rid n := fun k u => (V.later.ages j rid).subset (h k u)
theorem Line.ext (h : (w.ext N L dS dB).Line j rid) : w.Line j rid := List.Nodup.sublist (V.later.ages j rid).sublist h
theorem Did.ext {r} (h : w.Did j r) : (w.ext N L dS dB).Did j r := let ⟨run, o, n, u⟩ := h; ⟨run, o, n, V.later.1.subset u⟩
theorem Began.ext {a ts msg} (h : w.Began j v₀ o th H a ts msg) : (w.ext N L dS dB).Began j v₀ o th H a ts msg :=
  ⟨h.1.ext V, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, V.seen h.2.2.2.2.2.2.2⟩
theorem hint_ext {k h} (u : w.s.toChest.Hint j k h rid) : (noted w.s N).toChest.Hint j k h rid :=
  let ⟨t, n, a, b⟩ := u; ⟨t, n, V.seen a, b.imp_right fun ⟨h', c, x, d, e⟩ => ⟨h', c, x, V.seen d, V.sends e⟩⟩
/-- A party that sealed on a hash stood there before the logs grew. -/
theorem Inv.at_old (h : w.Inv m) (g : w.B.Gave .view v j) (a : (w.ext N L dS dB).At j o v H) : w.At j o v H := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o₀, r, H₀, a₀, -⟩ := h.records.view v j f a.2.1 u
  obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB) V.apart V.true (a₀.ext V) a
  exact a₀
theorem Inv.began_old (h : w.Inv m) {a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome) (b : (w.ext N L dS dB).Began j v₀ o th H a ts msg) :
    w.Began j v₀ o th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ j y b.1.2.1 u with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨_, -, t⟩ := (a₀.ext (dB := dB) V).2.2.2.2.1
    exact (Led.ne_tied V.apart b.2.2.2.2.2.2.2 .first t).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique V.apart (V.seen b₀.2.2.2.2.2.2.2) b.2.2.2.2.2.2.2 (ld.mono V.seen) .first
  obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB) V.apart V.true (b₀.1.ext V) b.1
  cases b₀.2.2.2.2.2.1.symm.trans b.2.2.2.2.2.1
  exact b₀
theorem Inv.said_old (h : w.Inv m) {y} (s : w.Spoke v j y) (a : (w.ext N L dS dB).At j o v H) : w.At j o v H := by
  rcases h.tags.true v j y a.2.1 s with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB) V.apart V.true (a₀.ext V) a
    exact a₀
  · obtain ⟨_, -, t⟩ := a.2.2.2.2.1
    exact (Led.ne_tied V.apart (V.seen b₀.2.2.2.2.2.2.2) (ld.mono V.seen) t).elim
omit V in
theorem Inv.begun_said (h : w.Inv m) (hj : j ∉ G.corrupt) (b : w.Begun v₀ j) : (w.B.said.lookup (v₀, j)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨o, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ j n hj u
  exact (all j (mem_sdiff.2 ⟨bg.2.2.2.1, bg.1.2.1⟩)).2
theorem ProcOk.ext {a a'} (h : w.ProcOk j a a') : (w.ext N L dS dB).ProcOk j a a' := by
  refine ⟨h.1, h.2.1, h.2.2.1, V.seen h.2.2.2.1, fun k u => V.sends (h.2.2.2.2.1 k u), fun l => (h.2.2.2.2.2 l).imp (And.imp_right (holds_ext V))
    fun ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ => ⟨o, H, p₁, p₂, p₃, p₄.ext V, p₅, p₆, p₇, p₈.ext V,
      p₉.imp_right fun ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q₀, q₁, q₂, q₃, b, spent, q₄, q₅, fun k => ?_⟩⟩⟩
  exact (q₆ k).imp_right fun ⟨c, ts, msg, r₁, r₂, r₃, r₄⟩ => ⟨c, ts, msg, r₁, V.seen r₂, r₃,
    r₄.imp_right fun ⟨X, y, s₁, s₂, s₃, s₄⟩ => ⟨X, y, s₁, s₂, s₃.mono V.seen, s₄⟩⟩
theorem Shaped.ext {S R l} (h : w.Shaped v S R l) : (w.ext N L dS dB).Shaped v S R l := by
  cases l
  exacts [let ⟨κ, o, H, a, b⟩ := h; ⟨κ, o, H, a.mono V.seen V.sends, b⟩, let ⟨t, n, a, b⟩ := h; ⟨t, n, V.seen a, b⟩]
theorem Failed.ext {κ} (h : w.Failed rid j κ) : (w.ext N L dS dB).Failed rid j κ :=
  ⟨let ⟨t, n, a, b⟩ := h.1; ⟨t, n, V.seen a, b⟩, fun c => let ⟨o, a, b⟩ := h.2 c; ⟨o, a.ext V, b⟩⟩
theorem Rooted.ext {t root} (h : w.Rooted rid t root) : (w.ext N L dS dB).Rooted rid t root :=
  ⟨let ⟨n, a⟩ := h.1; ⟨n, V.seen a⟩, h.2.1, V.later.ran h.2.2.1, h.2.2.2⟩
omit V in
/-- The process descends from each phase that its party opened at a lower age. -/
def Descends (w : Both W) (j : Party G) (a : Seat G) : Prop := ∀ v₀ o th H b ts msg, w.Began j v₀ o th H b ts msg → (w.B.said.lookup (v₀, j)).isSome →
  w.Line j o.x.rid → a.proc.live → a.proc.depth ≠ 0 → a.proc.rid = o.x.rid → w.opened (v₀, j) < a.proc.age →
    a.proc.th = th ∧ ready a.proc.memory ∧ ∀ τ ∈ ts, Spent a τ
theorem Inv.descends (h : w.Inv m) {q a} (u : (w.S.desk j).procs q = some a) : (w.ext N L dS dB).Descends j a := fun v₀ o th H b ts msg bg s l =>
  ((h.phases.opened j v₀ o th H b ts msg (h.began_old V s bg) s).2.2.2.2.2.2.2 (Line.ext V l)).1 q a u
theorem Inv.ext (h : w.Inv m) (nm : (w.ext N L dS dB).Names) (sto : (w.ext N L dS dB).Stores)
    (arm : ∀ j, (dB j).armed = (dS j).armed ∧ ∀ r ∈ (dS j).armed, (w.ext N L dS dB).Did j r)
    (old : ∀ j ∉ G.corrupt, ∀ q, (dS j).procs q = none ∧ (dB j).procs q = none ∨
      ∃ a a', (dS j).procs q = some a ∧ (dB j).procs q = some a' ∧ (w.ext N L dS dB).ProcOk j a a')
    (line : ∀ j q a, (dS j).procs q = some a → (w.ext N L dS dB).Descends j a) : (w.ext N L dS dB).Inv m := by
  obtain ⟨st, -, -, sl, rc, tg, ph, rn, pr⟩ := id h
  refine ⟨⟨rfl, fun j => ⟨fun u => (st.bad j).1 (st.log ▸ V.later.2 j u), fun u => V.later.1.subset (show w.S.log.Corrupt j from st.log ▸ (st.bad j).2 u)⟩,
      st.tidy, st.room, st.caps, rfl, V.fits, st.fallen, st.stock.named V.fresh, st.draws, V.sources, arm, V.true,
      fun z u => ⟨(st.sown z u).1, let ⟨κ, o, a, b, c⟩ := (st.sown z u).2; ⟨κ, o, a, b, c.mono V.seen V.sends⟩⟩,
      fun τ u S key k ts msg past a b => (st.signed τ u S key k ts msg past a b).imp V.later.stored (Did.ext V)⟩, nm, sto,
    { sl with inside := fun y u => ⟨(sl.inside y u).1, fun k => entered_ext V ((sl.inside y u).2 k)⟩ },
    ⟨fun v j f hj u => ?_, fun rid j f hj u => ?_, fun j v o H v' o' H' l g g' a a' => ?_, fun rid j κ u => (rc.failed rid j κ u).ext V,
      fun v j f o H u a => rc.hist v j f o H u (h.at_old V (by rw [Books.Gave, show w.B.formed.lookup _ = _ from u]; rfl) a),
      fun l v j x u => (rc.shape l v j x u).ext V⟩,
    { tg with mine := fun c j k v e hj u => ?_, said := fun c j k v e hj u => ?_, true := fun v j y hj u => ?_, echo := fun c j k v e u o H a => ?_,
              given := fun j o v H a g => tg.given j o v H (h.at_old V g a) g },
    ⟨fun j v₀ o th H a ts msg b s => ?_, fun v₀ j n hj u => ?_, fun j v₀ o th H a ts msg X v y s b ld sp => ?_, ph.apart, ph.loads, ph.below⟩,
    ⟨fun rid j p hj u => ?_, rn.dealt, fun rid t root u => (rn.roots rid t root u).ext V, rn.sids, rn.once, rn.based, rn.unlisted, rn.single⟩, old⟩
  · obtain ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rc.view v j f hj u
    exact ⟨o, r, H, p₁.ext V, p₂, p₃, p₄, p₅, p₆.ext V, p₇⟩
  · obtain ⟨o, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := rc.fail rid j f hj u
    exact ⟨o, v, H, p₁.ext V, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉.ext V, q₁, fun l v' o' H' g a => q₂ (l.ext V) v' o' H' g (h.at_old V g a), q₃⟩
  · exact rc.line j v o H v' o' H' (l.ext V) g g' (h.at_old V g a) (h.at_old V g' a')
  · exact (tg.mine c j k v e hj u).imp_right fun ⟨o, H, p₁, p₂⟩ => ⟨o, H, p₁.ext V, p₂⟩
  · exact (tg.said c j k v e hj u).imp_right fun ⟨o, x, p₁, p₂⟩ => ⟨o, x, p₁.ext V, p₂⟩
  · exact (tg.true v j y hj u).imp (fun ⟨o, H, p₁, p₂⟩ => ⟨o, H, p₁.ext V, p₂⟩) fun ⟨v₀, o, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄⟩ =>
      ⟨v₀, o, th, H, a, ts, msg, X, p₁.ext V, p₂, p₃.mono V.seen, p₄⟩
  · rcases tg.said c j k v e a.2.1 u with ⟨y, s, -⟩ | ⟨_, _, -, -, g, -⟩
    exacts [tg.echo c j k v e u o H (h.said_old V s a), tg.echo c j k v e u o H (h.at_old V g a)]
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ o th H a ts msg (h.began_old V s b) s
    exact ⟨fun S key k u => (p₁ S key k u).ext V, p₂, p₃, p₄, p₅, p₆, p₇.ext V, fun l => ⟨fun q c u => line j q c u v₀ o th H a ts msg b s l,
      fun v₀' o' th' H' a' ts' m' b' s' => (p₈ (l.ext V)).2 v₀' o' th' H' a' ts' m' (h.began_old V s' b') s'⟩⟩
  · obtain ⟨o, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄, p₅⟩ := ph.begun v₀ j n hj u
    exact ⟨o, th, H, a, ts, msg, root, p₁.ext V, p₂, p₃, p₄, fun X s => let ⟨v, y, q₁, q₂⟩ := p₅ X s; ⟨v, y, q₁.mono V.seen, q₂⟩⟩
  · rcases tg.true v j y b.1.2.1 sp with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, s₀, ld₀, -⟩
    · obtain ⟨_, -, t⟩ := (a₀.ext (dB := dB) V).2.2.2.2.1
      exact (Led.ne_tied V.apart b.2.2.2.2.2.2.2 ld t).elim
    obtain ⟨rfl, rfl, rfl, rfl, e⟩ := Led.unique V.apart (V.seen b₀.2.2.2.2.2.2.2) b.2.2.2.2.2.2.2 (ld₀.mono V.seen) ld
    have b' := h.began_old V s₀ b
    obtain ⟨rfl, rfl⟩ := At.same (w := w.ext N L dS dB) V.apart V.true (b₀.1.ext V) b.1
    cases b₀.2.2.2.2.2.1.symm.trans b'.2.2.2.2.2.1
    exact ph.tagged _ _ _ _ _ _ _ _ X v y s b' (e ▸ ld₀) sp
  · obtain ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₀, p₆⟩ := rn.base rid j p hj u
    refine ⟨o, root, v, H, p₁, p₂, p₃.ext V, p₄, p₅, p₀, fun f => ?_⟩
    obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₆ f
    refine ⟨q₁, q₂, q₀, fun v' o' H' a e₁ e₂ e₃ e₄ => q₃ v' o' H' (h.at_old V (e₃.resolve_left e₂).1 a) e₁ e₂ e₃ e₄, ?_⟩
    by_cases bt : ¬ isBatch o.t
    · rw [if_pos bt] at q₄ ⊢; exact q₄
    rw [if_neg bt] at q₄ ⊢
    split_ifs at q₄ ⊢
    · obtain ⟨r, list, th, s₁, s₂, s₃, s₄, v₅, ts₅, m₅, s₅, s₆⟩ := q₄
      refine ⟨r, list, th, V.seen s₁, s₂, fun v₀ o' th' H' a ts msg b bg => s₃ v₀ o' th' H' a ts msg (h.began_old V (h.begun_said hj bg) b) bg, ?_,
        v₅, ts₅, m₅, s₅, V.seen s₆⟩
      refine (congrArg (Mirror w.z _ · p _) (funext fun τ => propext ?_)).mpr s₄
      refine ⟨fun ⟨v₀, ts, msg, bg, o, mτ⟩ => ⟨v₀, ts, msg, bg, ?_, mτ⟩, fun ⟨v₀, ts, msg, bg, o, mτ⟩ => ⟨v₀, ts, msg, bg, V.seen o, mτ⟩⟩
      obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bg
      obtain ⟨_, _, _, _, _, _, _, b, -⟩ := ph.begun v₀ j n hj un
      exact V.apart.eq (V.seen b.2.2.2.2.2.2.2) o ▸ b.2.2.2.2.2.2.2
    · exact ⟨fun v₀ o' th' H' a ts msg b bg => q₄.1 v₀ o' th' H' a ts msg (h.began_old V (h.begun_said hj bg) b) bg, q₄.2⟩
/-- The stores stay if no share is stored. -/
theorem Inv.stores_ext (h : w.Inv m) (r₀ : ∀ j, (dS j).named = (w.S.desk j).named) (r' : ∀ j, (dB j).named = (w.B.desk j).named)
    (no : ∀ i run x y notes, .step i run x y notes ∈ L.events → y.stored = none ∨ .step i run x y notes ∈ w.S.log.events) : (w.ext N L dS dB).Stores := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₇, a₈⟩ := h.stores
  have r (j) : (dS j).records = (w.S.desk j).records := by rw [Desk.records, r₀]; rfl
  refine ⟨fun j => ?_, fun j hj y u => ?_, fun j run x y notes key u e => ?_, fun j hj y u => a₄ j hj y (r j ▸ u), fun j hj k hk y u y' u' => a₅ j hj k hk y (r j ▸ u) y' (r k ▸ u'),
    a₇, fun rid u => let ⟨t, root, a, b, c⟩ := a₈ rid u; ⟨t, root, a, b, fun j mj => let ⟨o, v, H, d, e⟩ := c j mj; ⟨o, v, H, d.ext V, e⟩⟩⟩
  · show ((dB j).named.map _) = (dS j).named.map _; rw [r₀, r']; exact a₁ j
  · obtain ⟨b, o, v, H, c, d⟩ := a₂ j hj y (r₀ j ▸ u); exact ⟨V.later.stored b, o, v, H, c.ext V, d⟩
  · exact a₃ j run x y notes key ((no _ _ _ _ _ u).resolve_left fun n => by cases n.symm.trans e) e
/-- The names, if no ciphertext is sent. -/
theorem Inv.names_ext (h : w.Inv m) (e₁ : N.sends = w.s.sends) (e₂ : N.ring.made = w.s.ring.made) (one : (N.named.map fun z => (z.i, z.j, z.h)).Nodup)
    (named : ∀ z ∈ N.named, z ∈ w.s.named ∨ (z.hidden = false → Opened w.s.vault.fallen (pairOf z.i z.j)) ∧
      ((∃ c ∈ N.ring.made, c.host = z.i ∧ c.ct = List.ofFn (z.h.from z.j z.i)) ∨ (z.i, List.ofFn (z.h.from z.j z.i)) ∈ N.ring.tried))
    (kinds : ∀ y ∈ N.kinds, y ∈ w.s.kinds ∨ Kind N.seen y.1 y.2)
    (roles : ∀ y ∈ N.roles, y ∈ w.s.roles ∨ ∃ t nonces, (.inl (.rid t nonces), y.1) ∈ N.seen ∧ y.2 = t.receivers) : let w' := w.ext N L dS dB
    (∀ y ∈ N.names, y ∈ w.s.names ∨ ∃ i j o, w'.At i o o.x.th [] ∧ isBatch o.t ∧ y = ((o.x.rid, pairOf i j), o.ring j)) →
    (∀ y ∈ N.truth, y ∈ w.s.truth ∨ ∃ i j o, w'.At i o o.x.th [] ∧ ¬ isBatch o.t ∧ j ∉ G.corrupt ∧ y = ((o.x.rid, pairOf i j), o.ring j) ∧
      w'.s.toChest.Hint i j (o.ring j) o.x.rid) →
    (∀ y ∈ N.offs, y ∈ w.s.offs ∨ ∃ i j o, w'.At i o o.x.th [] ∧ ¬ isBatch o.t ∧ j ∉ G.corrupt ∧ y = (o.x.rid, pairOf i j, o.ring j) ∧
      (w'.s.Sound → ¬ w'.s.toChest.Hint i j (o.ring j) o.x.rid)) → w'.Names := by
  intro w' names truth offs
  have n := h.names
  refine { n with
    sends := fun y u => ?_, whole := by show ∀ j src t i, (N.sends.lookup _).isSome → ∀ k ∈ _, (N.sends.lookup _).isSome; rw [e₁]; exact n.whole
    single := one
    named := fun z u => (named z u).elim (fun u => ⟨(n.named z u).1, (n.named z u).2.imp (fun ⟨c, a, b⟩ => ⟨c, V.made a, b⟩) (V.tried ·)⟩) id
    kinds := fun y u => (kinds y u).elim (fun u => (n.kinds y u).mono V.seen) id
    flows := fun y u => let ⟨r, a, b⟩ := n.flows y u; ⟨r, V.rks a, b.mono V.seen⟩
    roles := fun y u => (roles y u).elim (fun u => let ⟨t, x, a, b⟩ := n.roles y u; ⟨t, x, V.seen a, b⟩) id
    names := fun y u => (names y u).elim (fun u => ⟨(n.names y u).1.mono V.seen, fun c => let ⟨i, j, o, a, b⟩ := (n.names y u).2 c; ⟨i, j, o, a.ext V, b⟩⟩)
      fun ⟨i, j, o, a, b, c⟩ => ⟨by have := a.kind.1; rw [b] at this; rw [c]; exact this, fun _ => ⟨i, j, o, a, b, c⟩⟩
    truth := fun y u => (truth y u).elim (fun u => ⟨(n.truth y u).1.mono V.seen, fun c => let ⟨i, j, o, a, b, c, d, e⟩ := (n.truth y u).2 c; ⟨i, j, o, a.ext V, b, c, d, hint_ext V e⟩⟩)
      fun ⟨i, j, o, a, b, c, d, e⟩ => ⟨by have := a.kind.1; rw [Bool.eq_false_iff.2 b] at this; rw [d]; exact this, fun _ => ⟨i, j, o, a, b, c, d, e⟩⟩
    offs := fun y u => (offs y u).elim (fun u => ⟨(n.offs y u).1.mono V.seen, fun c => ?_⟩)
      fun ⟨i, j, o, a, b, c, d, e⟩ => ⟨by have := a.kind.1; rw [Bool.eq_false_iff.2 b] at this; rw [d]; exact this, fun _ => ⟨i, j, o, a, b, c, d, e⟩⟩
    used := fun y u => (n.used y u).imp_left fun ⟨t, x, a⟩ => ⟨t, x, V.seen a⟩ }
  · obtain ⟨a, ⟨x, b⟩, c⟩ := n.sends y (e₁ ▸ u); exact ⟨a, ⟨x, V.seen b⟩, fun k => let ⟨z, d, e⟩ := c k; ⟨z, V.made d, e⟩⟩
  · obtain ⟨i, j, o, a, b, c, d, e⟩ := (n.offs y u).2 c
    refine ⟨i, j, o, a.ext V, b, c, d, fun f ⟨t, x, r, k⟩ => e ⟨e₂ ▸ f.1, fun z u v => f.2.1 z (V.made u) (V.tried v), f.2.2⟩ ?_⟩
    obtain ⟨n₀, -, -, r₀, -⟩ := a.named
    obtain ⟨rfl, rfl⟩ := Hashed.rid.inj (V.apart.eq (V.seen r₀) r)
    refine ⟨_, _, r₀, k.imp_right fun ⟨h', c', x, s₁, s₂⟩ => ?_⟩
    have s₂' : _ ∈ w.s.sends := e₁ ▸ (show _ ∈ N.sends from s₂)
    obtain ⟨-, ⟨z, s₃⟩, -⟩ := n.sends _ s₂'
    have := (V.true.1 _ s₁).trans (V.true.1 _ (V.seen s₃)).symm
    exact ⟨h', c', x, (show n₀ j = z from this) ▸ s₃, s₂'⟩
end
/-- The names, if only hashes are added. -/
theorem Inv.names_hashed (h : w.Inv m) {new L dS dB} (V : w.Wider (hashed w.s new) L dS) : (w.ext (hashed w.s new) L dS dB).Names :=
  h.names_ext V rfl rfl h.names.single (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) fun _ => .inl

/-! ## A process leaves its desk and comes back -/
theorem Shifted.mend {o a'} (h : w.Shifted o a') (b : Books W) (i : Party G) : w.Shifted o (b.mended i a') := fun k c u => by
  obtain ⟨c', u', rfl⟩ := Option.map_eq_some_iff.1 (show a'.proc.memory.batch.map _ = some c from u)
  exact h k c' u'
theorem ProcOk.mended {a a'} (h : w.ProcOk i a a') (b : Books W) : w.ProcOk i a (b.mended i a') :=
  ⟨h.1.mended b, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun l => (h.2.2.2.2.2 l).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄⟩ => ⟨o, H, p₁, p₂, p₃.mend b i, p₄⟩⟩
abbrev mendedDesk (w : Both W) (i : Party G) : Desk G := { w.B.desk i with procs := fun q => ((w.B.desk i).procs q).map (w.B.mended i) }
/-- The desk d with process p set and the records y added. -/
abbrev placed (d : Desk G) (p : ℕ) (a : Option (Seat G)) (y : Option (Bytes × Record G) := none) : Desk G :=
  { d with named := d.named ++ y.toList, procs := update d.procs p a }
/-- The logs grow, the shadows of i take the open messages, process p of i leaves both desks, and the records y and y' are added. -/
def grown (w : Both W) (i : Party G) (p : ℕ) (N : Notes G) (e : Event (layered W)) (y y' : Option (Bytes × Record G) := none) : Both W :=
  w.ext N (w.S.log.add e) (update w.S.desk i (placed (w.S.desk i) p none y)) (update w.B.desk i (placed (w.mendedDesk i) p none y'))
theorem recs_placed (d : Party G → Desk G) (a y j) : (d j).named <+: (update d i (placed (d i) p a y) j).named := by
  by_cases c : j = i
  · subst c; rw [update_self]; exact List.prefix_append ..
  · rw [update_of_ne c]
theorem recs_same (d : Party G → Desk G) {d' : Desk G} (e : d'.named = (d i).named) (j) : (update d i d' j).named = (d j).named := by
  by_cases c : j = i
  · subst c; rw [update_self, e]
  · rw [update_of_ne c]
/-- Both desks of i change alike, with processes that were there before. -/
theorem Inv.desks (h : w.Inv m) {N L} {d d' : Desk G} (V : w.Wider N L (update w.S.desk i d)) : let w' := w.ext N L (update w.S.desk i d) (update w.B.desk i d')
    w'.Names → w'.Stores → (d'.armed = d.armed ∧ ∀ r ∈ d.armed, w'.Did i r) →
    (∀ q, d.procs q = none ∧ d'.procs q = none ∨ ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') → w'.Inv m := by
  intro w' nm sto arm old
  refine h.ext V nm sto (fun j => ?_) (fun j hj q => ?_) fun j q a u => ?_
  · by_cases c : j = i
    · subst c; simp only [update_self]; exact arm
    · simp only [update_of_ne c]; exact ⟨(h.static.armed j).1, fun r u => ((h.static.armed j).2 r u).ext V⟩
  · by_cases c : j = i
    swap; · simp only [update_of_ne c]; exact (h.procs j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.ext V⟩
    subst c; simp only [update_self]
    obtain n | ⟨q', e, e'⟩ := old q
    · exact .inl n
    rw [e, e']
    exact (h.procs j hj q').imp (fun u => by simp [u.1, u.2]) fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, _, p₁, by simp only [p₂]; rfl, (p₃.mended _).ext V⟩
  · by_cases c : j = i
    swap; · exact h.descends V (q := q) (by simpa only [update_of_ne c] using u)
    subst c; rw [update_self] at u
    obtain n | ⟨q', e, -⟩ := old q
    · cases n.1.symm.trans u
    exact h.descends V (e ▸ u)
theorem Inv.grow (h : w.Inv m) {N e y y'} (V : w.Wider N (w.S.log.add e) (update w.S.desk i (placed (w.S.desk i) p none y)))
    (nm : (w.grown i p N e y y').Names) (sto : (w.grown i p N e y y').Stores) : (w.grown i p N e y y').Inv m :=
  h.desks V nm sto ⟨(h.static.armed i).1, fun r u => ((h.static.armed i).2 r u).ext V⟩ fun q => by
    by_cases c : q = p
    · subst c; exact .inl ⟨update_self .., update_self ..⟩
    · exact .inr ⟨q, update_of_ne c .., update_of_ne c ..⟩
theorem stored_step {L : Log (layered W)} {x} {y : Said G} (n : y.stored = none) (key) (u : Stored (L.add (.step i run x y [])) key) : Stored L key := by
  obtain ⟨j, r, x', y', n', a, b⟩ := u
  rcases List.mem_cons.1 a with a | a
  · cases a; cases n.symm.trans b
  · exact ⟨j, r, x', y', n', a, b⟩
theorem none_step {L : Log (layered W)} {x} {y : Said G} (n : y.stored = none) (j r x' y' n') (u : .step j r x' y' n' ∈ (L.add (.step i run x y [])).events) :
    y'.stored = none ∨ .step j r x' y' n' ∈ L.events := (List.mem_cons.1 u).imp_left fun a => by cases a; exact n
theorem Inv.stores_grown (h : w.Inv m) {N x} {y : Said G} (V : w.Wider N (w.S.log.add (.step i run x y [])) (update w.S.desk i (placed (w.S.desk i) p none)))
    (n : y.stored = none) : (w.grown i p N (.step i run x y [])).Stores :=
  h.stores_ext V (recs_same _ (List.append_nil _)) (recs_same _ (List.append_nil _)) (none_step n)
/-- A step that stores nothing and adds only hashes, none of them a nonce. -/
theorem Inv.grow_hashed (h : w.Inv m) {new x} {y : Said G} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inl c), v) ∉ new)
    (n : y.stored = none) : w.Wider (hashed w.s new) (w.S.log.add (.step i run x y [])) (update w.S.desk i (placed (w.S.desk i) p none)) ∧
      (w.grown i p (hashed w.s new) (.step i run x y [])).Inv m :=
  have V := h.wider A tr (later_step ..) (recs_placed _ _ _) no
  ⟨V, h.grow V (h.names_hashed V) (h.stores_grown V n)⟩
/-- Process p of i joins both desks. -/
def seated (w : Both W) (i : Party G) (p : ℕ) (a a' : Seat G) : Both W := { w with
  S := { w.S with desk := update w.S.desk i { w.S.desk i with procs := update (w.S.desk i).procs p (some a) } }
  B := { w.B with desk := update w.B.desk i { w.B.desk i with procs := update (w.B.desk i).procs p (some a') } } }
theorem Inv.seat (h : w.Inv m) (A : w.s.seen.Apart) (hi : i ∉ G.corrupt) {a a'} (ok : w.ProcOk i a a') (line : w.Descends i a) : (w.seated i p a a').Inv m := by
  let dS := update w.S.desk i { w.S.desk i with procs := update (w.S.desk i).procs p (some a) }
  let dB := update w.B.desk i { w.B.desk i with procs := update (w.B.desk i).procs p (some a') }
  have r : ∀ j, (dS j).named = (w.S.desk j).named := recs_same _ rfl
  have V : w.Wider (hashed w.s []) w.S.log dS := h.wider A ⟨nofun, nofun⟩ (.refl _) (fun j => r j ▸ List.prefix_refl _) nofun
  have e : w.seated i p a a' = w.ext (hashed w.s []) w.S.log dS dB := by
    simp only [seated, ext, dS, dB, List.nil_append]; rw [h.static.log, h.static.chest]; congr 1
  rw [e]
  refine h.ext V (h.names_hashed V) (h.stores_ext V r (recs_same _ rfl) fun _ _ _ _ _ => .inr) (fun j => ?_) (fun j hj q => ?_) fun j q c u => ?_
  · have := h.static.armed j
    by_cases c : j = i
    · subst c; simp only [dS, dB, update_self]; exact ⟨this.1, fun r u => (this.2 r u).ext V⟩
    · simp only [dS, dB, update_of_ne c]; exact ⟨this.1, fun r u => (this.2 r u).ext V⟩
  · have old : _ ∨ ∃ c c', (w.S.desk j).procs q = some c ∧ (w.B.desk j).procs q = some c' ∧ (w.ext _ _ dS dB).ProcOk j c c' :=
      (h.procs j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.ext V⟩
    by_cases c : j = i
    swap; · simp only [dS, dB, update_of_ne c]; exact old
    subst c; simp only [dS, dB, update_self]
    by_cases c : q = p
    · subst c; exact .inr ⟨a, a', update_self .., update_self .., ok.ext V⟩
    · simp only [update_of_ne c]; exact old
  · by_cases e : j = i
    swap; · simp only [dS, update_of_ne e] at u; exact h.descends V u
    subst e; simp only [dS, update_self] at u
    by_cases e : q = p
    · subst e; rw [update_self] at u; cases u
      exact fun v₀ o th H b ts msg bg s l => line v₀ o th H b ts msg (h.began_old V s bg) s l
    · rw [update_of_ne e] at u; exact h.descends V u

/-! ## Chains of hashes -/
section
variable {g j j' k : Party G} {o o' : Origin G} {v v' : Dig} {H H' : Path G}
theorem Inv.met (h : w.Inv m) (l v j k c) : w.s.Met l v j k c ↔ w.B.Met l v j k c := by
  refine ⟨fun ⟨x, a, b⟩ => let ⟨f, c, d⟩ := h.seals.ring _ x a; ⟨f, c, d ▸ b⟩, fun ⟨f, a, b⟩ => ?_⟩
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 ((h.seals.gave l v j).2 (by rw [Books.Gave, a]; rfl))
  obtain ⟨f', c, d⟩ := h.seals.ring _ x e
  cases a.symm.trans c
  exact ⟨x, e, d ▸ b⟩
theorem Inv.out (h : w.Inv m) (l v S j κ) : w.s.Out l v S j κ ↔ w.B.Out l v S j κ := forall₂_congr fun _ _ => h.met ..
theorem Open.gave (op : w.Open j o v H) (ne : H ≠ []) (hg : g ∈ tagging o.t (H.length + 1) \ G.corrupt) : w.B.Gave .view v g := by
  obtain ⟨a, b⟩ := op.resolve_left ne
  by_cases c : g = j
  · exact c ▸ a
  · obtain ⟨x, e, -⟩ := b g (mem_sdiff.2 ⟨mem_erase.2 ⟨c, (mem_sdiff.1 hg).1⟩, (mem_sdiff.1 hg).2⟩)
    rw [Books.Gave, e]; rfl
/-- A party that sealed on a hash stands there. -/
theorem Inv.gave_at (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) (hg : g ∉ G.corrupt) (u : w.B.Gave .view v g) :
    ∃ o' H', w.At g o' v H' ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ H'.length = H.length ∧ w.Passed g o' H' ∧ w.Sent o' H' ∧
      w.s.formed.lookup (.view, v, g) = some (tagging o.t (H.length + 1), o'.ring) := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨o₀, r, H₀, a₀, ps, -, st, -, -, -, -, -, -, -, -, -, hd, -⟩ := h.records.view v g f hg u
  obtain ⟨e₁, e₂, -, -, len, -⟩ := a₀.across A a
  exact ⟨o₀, _, a₀, e₁, e₂, len, ps, st, e₁ ▸ len ▸ hd.1⟩
/-- Two open hashes of one depth in a session are equal if a good party tags at this depth: Lemma 2. -/
theorem Inv.chain (h : w.Inv m) (A : w.s.seen.Apart) (hg : g ∈ tagging o.t (H.length + 1) \ G.corrupt) (ln : w.Line g o.x.rid)
    (a : w.At j o v H) (a' : w.At j' o' v' H') (e : o'.x.rid = o.x.rid) (len : H'.length = H.length) (ne : H ≠ [])
    (op : w.Open j o v H) (op' : w.Open j' o' v' H') : v' = v := by
  have et := (a'.rid A a e).1
  have g₁ := op.gave ne hg
  have g₂ := op'.gave (fun c => ne (List.length_eq_zero_iff.1 (by rw [← len, c]; rfl))) (g := g) (by rw [et, len]; exact hg)
  obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 g₁
  obtain ⟨o₂, H₂, a₂, -, e₂, l₂, -⟩ := h.gave_at A a' (mem_sdiff.1 hg).2 g₂
  exact h.records.line g v o₁ H₁ v' o₂ H₂ (e₁ ▸ ln) g₁ g₂ a₁ a₂ (by rw [e₁, e₂, e]) (by omega)
theorem batch_iff {t : Task G} : isBatch t ↔ ∃ S key K, t = .batch S key K := by cases t <;> simp [isBatch]
theorem At.admits (a : w.At j o v H) (b : isBatch o.t) : Admits o.x.i (mine o.recs o.x.i) o.t := Core.admits b a.2.2.1 a.mem
theorem mates_batch {t : Task G} (b : isBatch t) (i) : mates i t = ∅ := by obtain ⟨_, _, _, rfl⟩ := batch_iff.1 b; rfl
/-- A batch whose good signer has disclosed has no open hash at the commit round or after it. -/
theorem Inv.early (h : w.Inv m) (A : w.s.seen.Apart) (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (a : w.At j o v H) (ne : H ≠ [])
    (op : w.Open j o v H) (f : w.B.Gave .failed o.x.rid g) : H.length + 1 < lockAt o.t := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨o₀, v₀, H₀, a₀, b₀, e₀, -, s₀, p₀, c₀, -, -, -, bd, -⟩ := h.records.fail o.x.rid g y (mem_sdiff.1 hg).2 u
  have et := (a₀.rid A a e₀).1
  have gv := op.gave ne (g := g) (by
    rw [tagging_batch (et ▸ b₀)]; exact mem_sdiff.2 ⟨OnBytes.Core.Both.signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩)
  obtain ⟨o₁, H₁, a₁, -, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 gv
  have le := bd ln v o₁ H₁ gv a₁ e₁
  rw [Both.A, run_batch b₀] at p₀ c₀
  obtain ⟨s₁, s₂, -⟩ := OnBytes.Core.Sent.stage (a₀.admits b₀) ((sent_batch b₀).1 s₀)
  rw [show (flat H₀).length = H₀.length from List.length_map _, et] at s₁ s₂
  have n₁ : ¬ lockAt o.t < H₀.length + 1 := fun c => by have := s₁.2 c; rw [← et, p₀] at this; cases this
  have n₂ : H₀.length + 1 ≠ lockAt o.t := fun c => c₀ (et ▸ s₂.2 c)
  omega
/-- All who sealed on a hash did so under one label and among one set, and each party with one ring. -/
theorem Inv.agreed (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) :
    (∀ y ∈ w.s.formed, y.1.2.1 = v → y.1.1 = .view ∧ y.2.1 = tagging o.t (H.length + 1) ∧ (y.1.2.2 = j → y.2.2 = o.ring) ∧ y.2.2.new = o.ring.new) ∧
    (isBatch o.t → ∀ y ∈ w.s.formed, y.1.2.1 = o.x.rid → y.1.1 = .failed ∧ y.2.1 = o.t.parties ∧ (y.1.2.2 = j → y.2.2 = o.ring) ∧ y.2.2.new = o.ring.new) := by
  have gave {l v j S} (u : ((l, v, j), S) ∈ w.s.formed) : w.B.Gave l v j := (h.seals.gave l v j).1 (by rw [Mid.Gave, h.seals.formed _ u]; rfl)
  have sh {y} (u : y ∈ w.s.formed) : w.Shaped y.1.2.1 y.2.1 y.2.2.new y.1.1 := h.records.shape _ _ _ _ (h.seals.formed _ u)
  obtain ⟨n₀, -, -, r₀, -⟩ := a.named
  obtain ⟨κ, -, ta⟩ := a.2.2.2.2.1
  refine ⟨fun ⟨⟨l, v', j'⟩, S⟩ u e => ?_, fun b ⟨⟨l, v', j'⟩, S⟩ u e => ?_⟩ <;> obtain rfl : v' = _ := e <;> cases l
  · obtain ⟨κ₀, o₀, H₀, t₀, -, e, e'⟩ := sh u
    obtain ⟨e₁, -, -, -, len, -⟩ := t₀.across A ta
    refine ⟨rfl, e₁ ▸ len ▸ e, fun c => ?_, by rw [a.new, ← e₁]; exact e'⟩
    cases c
    obtain ⟨o₁, H₁, a₁, et, -, -, -, -, e⟩ := h.gave_at A a a.2.1 (gave u)
    cases (h.seals.formed _ u).symm.trans e
    rw [(a₁.same A h.static.seen a).1]
  · obtain ⟨t₀, n, r, -⟩ := sh u
    exact (a.ne_rid A r).elim
  · obtain ⟨κ₀, o₀, H₀, t₀, -⟩ := sh u
    exact (t₀.ne_rid A r₀).elim
  · obtain ⟨t₀, n, r, -, e, e'⟩ := sh u
    cases (Hashed.rid.inj (A.eq r r₀)).1
    refine ⟨rfl, e, fun c => ?_, by rw [a.new]; exact e'⟩
    cases c
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (gave u)
    obtain ⟨o₀, v₀, H₀, a₀, -, e₀, -, -, -, -, -, -, hd, -⟩ := h.records.fail _ _ y a.2.1 e
    cases (h.seals.formed _ u).symm.trans hd.1
    exact ((((a.rid A a₀ e₀.symm).2 rfl).2.2.2 b).1).symm
theorem Inv.agrees (hG : G.Ok) (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) :
    (j ∈ tagging o.t (H.length + 1) → w.s.Agrees .view v (tagging o.t (H.length + 1)) j o.ring) ∧ (isBatch o.t → w.s.Agrees .failed o.x.rid o.t.parties j o.ring) :=
  have inj := a.new ▸ number_injOn (fit_of_ok hG) a.2.2.1
  ⟨fun u => ⟨(h.agreed A a).1, u, inj.mono (coe_subset.2 tagging_sub)⟩,
    fun b => ⟨(h.agreed A a).2 b, everyone_batch b ▸ a.2.2.2.1, inj.mono (coe_subset.2 subset_union_left)⟩⟩
theorem _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core.Tied.kept {g : Fix G} {l n κ} (h : Tied g l n κ o v H) (u : k ∉ mates o.x.i o.t) : o.ring k = κ k := by
  induction h with
  | batch _ _ _ e => rw [e]
  | key _ _ _ _ _ _ _ _ _ _ _ e => rw [e]; exact if_neg u
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
/-- Two parties that read one sharing hold one name for their stored key. -/
theorem Inv.ring_old (h : w.Inv m) (a : w.At j o v H) (a' : w.At k o' v' H') (e : o'.t = o.t) (pj : j ∈ o.t.parties) (pk : k ∈ o.t.parties) (ne : j ≠ k)
    (key : (keyIn o.t).isSome) (u : k ∉ mates j o.t) (u' : j ∉ mates k o.t) : o.ring k = o'.ring j := by
  obtain ⟨rfl, hj, -, -, ⟨κ, r, t⟩, -⟩ := a
  obtain ⟨rfl, hk, -, -, ⟨κ', r', t'⟩, -⟩ := a'
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 key
  rw [e] at r'
  rw [t.kept u, t'.kept (e ▸ u')]
  obtain ⟨z, mz, ez⟩ := heldIn_mem r pj ey; obtain ⟨z', mz', ez'⟩ := heldIn_mem r' pk ey
  exact (ez _).trans ((h.stores.rings _ hj _ hk _ mz _ mz' rfl ne).trans (ez' _).symm)
theorem Inv.ring_batch (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At j o v H) (a' : w.At k o' v' H') (e : o'.x.rid = o.x.rid) (b : isBatch o.t) (ne : j ≠ k) :
    o.ring k = o'.ring j := by
  have et := (a'.rid A a e).1
  refine h.ring_old a a' et (everyone_batch b ▸ a.2.2.2.1) (everyone_batch b ▸ et ▸ a'.2.2.2.1) ne ?_ (by simp [mates_batch b]) (by simp [mates_batch b])
  obtain ⟨_, _, _, c⟩ := batch_iff.1 b; rw [c]; rfl
end
/-- The parties of which one must be good. -/
abbrev eligible (t : Task G) : Finset (Party G) := if t matches .batch .. then t.signers else everyone t
theorem good_party {L : Log (layered W)} (bad : ∀ i, L.Corrupt i ↔ i ∈ G.corrupt) {t rid} (b : Budget L) (r : Ran L t rid) :
    ∃ g ∈ eligible t \ G.corrupt, (ages L g rid).Nodup :=
  let ⟨g, mg, c, nd⟩ := b.2 t rid r; ⟨g, mem_sdiff.2 ⟨mg, fun u => c ((bad g).2 u)⟩, nd⟩
theorem ran_step {L : Log (layered W)} {x} {y : Said G} {t rid n} (e : y.mark = some (t, rid, n)) : Ran (L.add (.step i run x y [])) t rid :=
  ⟨i, run, x, y, n, [], .head _, e⟩
theorem eligible_tags {t : Task G} {d} (h : d ≤ 5 ∨ ¬ t matches .reshare ..) : eligible t ⊆ tagging t d := by
  cases t with
  | batch => exact OnBytes.Core.Both.signers_taggers
  | keygen ρ => rw [tagging_keygen]; exact (everyone_keygen ρ).le
  | reshare => exact (tagging_early (by simp [isBatch]) (h.resolve_right (by simp))).ge
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
