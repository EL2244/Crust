import MoulinMajority.Sealed.Identify.Proof.SureLife
import MoulinMajority.Sealed.Identify.Proof.SureKept
/-! # Findings are sound at each table -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
theorem mem_bind {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {p : Prog Q R α} {k : α → Prog Q R β} {b : β} (h : b ∈ (fixed g (p >>= k)).support) :
    ∃ a ∈ (fixed g p).support, b ∈ (fixed g (k a)).support := by
  induction p with
  | ret a => exact ⟨a, (PMF.mem_support_pure_iff ..).2 rfl, h⟩
  | draw q f ih =>
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨a, u, v⟩ := ih y h
    exact ⟨a, (PMF.mem_support_bind_iff ..).2 ⟨y, hy, u⟩, v⟩
  | ask x f ih => exact ih _ h
theorem fixed_left (o : Table G) (p : X α) : fixed o (p.via fun z => (.ask (.inl z) .ret : Prog (Oracle G) (Oracle.Ans G) _)) = fixed (fun z => o (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact ih _
/-- The set-up ends with a world of keys and stores. -/
theorem setup_ends {o : Table G} {y} (hy : y ∈ (fixed o (layered D).setup).support) : ∃ (w : World D) (r : _), w.o = o ∧ w.pub = y.1 ∧ y.2.1 = (fun i => (w.st i, {})) ∧
    w.pub.1 = w.recs.map (·.2.1) ∧ r ∈ (fixed (fun z => o (.inl z)) (D.driver.serve Sessions.core GameState.init)).support ∧ w.recs = r.2.2.stored.filter (r.1.2 ·.2.1) := by
  obtain ⟨⟨⟨v, keep⟩, s⟩, hr, hy⟩ := mem_bind hy
  obtain ⟨K, -, hy⟩ := mem_bind hy
  obtain ⟨hedge, -, hy⟩ := mem_bind hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  exact ⟨⟨o, K, _, hedge, _⟩, _, rfl, rfl, rfl, rfl, fixed_left o _ ▸ hr, rfl⟩
theorem ends (hG : G.Ok) (reads : Reads D dec) (B : Cheaters D) (n) (o : Table G) : ∀ y ∈ (fixed o ((model D).play G.corrupt (B.joined dec n))).support,
    ∃ (w : World D) (r : _) (m : Held G) (tr : _), w.o = o ∧ r ∈ (fixed (fun z => o (.inl z)) (D.driver.serve Sessions.core GameState.init)).support ∧
      w.recs = r.2.2.stored.filter (r.1.2 ·.2.1) ∧ Base w (y.2, tr) ∧ y.1.2 = m.read ∧ y.1.1.2.2.2 = m.missed ∧ (Clashed w m ∨ Traced w m (y.2, tr) ∧
        Lived y.1.1.1.committee {} y.1.1.2.2.1 y.1.1.2.1 ∧ ∀ x ∈ y.1.1.2.2.1, Judged w y.1.1.1.committee m (y.2, tr) x) := fun y hy => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, hr, recs⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have b₀ : Base w ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D) :=
    ⟨rfl, fun i => by simp [Log.Corrupt], fun _ => rfl, kept⟩
  obtain ⟨m, tr, e, u⟩ := joined_sound (dec := dec) B (Q := fun y m z => Base w z ∧ y.2.2.2 = m.missed ∧ (Clashed w m ∨ Traced w m z ∧
      Lived y.1.committee {} y.2.2.1 y.2.1 ∧ ∀ x ∈ y.2.2.1, Judged w y.1.committee m z x)) (fun a z' fr => by
    have b := base_steady.free fr b₀
    refine (life_rule (p := {}) hG reads ?_ n b nofun).both base_steady b fun _ _ _ b' u => ⟨b', rfl, u.imp_right fun u =>
      ⟨u.1 ⟨by rw [fr.trace]; nofun, nofun⟩, u.2⟩⟩
    split_ifs with e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
    · omega) y hy
  exact ⟨w, r, m, tr, rfl, hr, recs, u.1, e, u.2⟩
theorem Clashed.out {tr} {y : (RunSummary G × List (Read G)) × Config (layered D)} (b : Base w (y.2, tr)) (e : y.1.2 = m.read) (u : Clashed w m) :
    ∃ x ∈ y.1.2, x.Clash w.o fun i => (y.2.state i).1.2.1 := by
  have : (fun i => (y.2.state i).1.2.1) = w.keys := funext fun i => by rw [b.st i]; rfl
  rw [this, e]; exact u
theorem sureApart : SureApart := fun G V D dec B n o hG reads y hy => by
  obtain ⟨w, r, m, tr, rfl, -, -, b, e, e', u⟩ := ends hG reads B n o y hy
  exact u.imp (Clashed.out b e) fun u x hx => e' ▸ (u.2.2 x hx).2.1
theorem sure_of (members : ∀ (G : Setup), G.Ok → ∀ {α} (o : Oracles) (p : Prog (Move G) Move.Reply α), ∀ y ∈ (fixed o (p.serve Sessions.core GameState.init)).support,
    ∀ x ∈ y.2.2.reports, (G.members x.2.committee).Nonempty) : Identify.Sure := fun G V D dec B n o hG reads rep y hy kept => by
  obtain ⟨w, r, m, tr, rfl, hr, recs, b, e, e', u⟩ := ends hG reads B n o y hy
  rcases u with u | ⟨-, lived, u⟩
  · exact .inr (.inl (Clashed.out b e u))
  by_cases c : Crooked w m (y.2, tr)
  · obtain ⟨S, key, K, rid, th, ph, k, ok, all, off⟩ := c
    exact .inr (.inr ⟨S, key, K, rid, th, ph, b.pub ▸ k, ok, fun j hj => let ⟨p, a, _, u⟩ := all j hj; ⟨p, a, u⟩, off⟩)
  refine .inl ⟨?_, lived, fun x hx => ⟨(u x hx).1, e' ▸ (u x hx).2.2.resolve_left c⟩⟩
  rw [show y.2.log.pub = w.pub from b.pub, b.kept, recs] at kept
  obtain ⟨x, hx, e⟩ := List.mem_map.1 kept
  obtain ⟨j, hj⟩ := rep _ r hr x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
  exact e ▸ members G hG _ _ r hr _ hj
theorem sure : Identify.Sure := sure_of fun _ hG _ o p => reports_members hG o p
end MoulinMajority.Sealed.Identify.Sure
