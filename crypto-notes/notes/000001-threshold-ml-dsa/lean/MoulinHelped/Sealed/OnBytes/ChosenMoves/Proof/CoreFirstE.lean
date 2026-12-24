import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreFirstD
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMore
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreInner
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreGame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.First
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open Both
open MoulinHelped.Sealed.OnBytes.Core (lookup_at lookup_ne lookup_mem)
variable {w : Both W} {m : ℕ} {g : Fix G} {i : Party G} {o : Origin G}

theorem acts_lifts {f : α → Deeds G β} (l : List α) (b : Books W) {v σ σ'} (h : rights g (l.mapM f) σ = .pure (v, σ')) :
    acts g (l.mapM fun a => (liftM (f a) : Act W β)) b σ = .pure ((v, b), σ') := by
  have (l : List α) : (l.mapM fun a => (liftM (f a) : Act W β)).run b = (·, b) <$> l.mapM f := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, List.mapM_cons, _root_.map_bind]
      show (f a >>= fun y => pure (y, b)) >>= _ = _
      rw [LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      rw [pure_bind, _root_.map_bind]
      show (StateT.run (l.mapM fun a => (liftM (f a) : Act W β)) b >>= fun r => (pure (y :: r.1, r.2) : Deeds G _)) = _
      rw [ih, bind_map_left]; rfl
  rw [acts, this]; exact rights_map _ h
theorem root_task (h : w.Inv m) (A : w.s.seen.Apart) {j v H t root} (a : w.At j o v H) (e : w.B.roots.lookup o.x.rid = some (t, root)) : t = o.t := by
  obtain ⟨⟨n, u⟩, -⟩ := h.runs.roots _ _ _ e
  obtain ⟨n', -, -, u', -⟩ := a.named
  exact (Hashed.rid.inj (A.eq u u')).1
/-- The game holds the shares of a sharing that an honest party stored. -/
theorem shares_held (h : w.Inv m) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) :
    (∀ j ∈ o.t.parties \ G.corrupt, (w.z.2.share o.t j).isSome) ∧ ∀ k ∈ keyIn o.t, k ∈ w.d.stored := by
  obtain ⟨-, hi, ok, -, ⟨κ, hd, -⟩, -⟩ := a
  have all {key} (k : keyIn o.t = some key) (sub : o.t.parties ⊆ G.members key.committee) (j) (mj : j ∈ o.t.parties \ G.corrupt) : ∃ x, (j, key, x) ∈ w.z.2.stored :=
    let ⟨_, mz, _⟩ := heldIn_mem hd hp k; (h.stores.game i hi _ mz).1 j (mem_sdiff.2 ⟨sub (mem_sdiff.1 mj).1, (mem_sdiff.1 mj).2⟩)
  have known {key} (k : keyIn o.t = some key) (sub : o.t.parties ⊆ G.members key.committee) : key ∈ w.d.stored :=
    let ⟨x, u⟩ := all k sub i (mem_sdiff.2 ⟨hp, hi⟩); h.static.tidy.stored ▸ List.mem_map.2 ⟨_, u, rfl⟩
  generalize o.t = t at ok all known
  cases t with
  | keygen => exact ⟨fun _ _ => rfl, nofun⟩
  | batch S key K =>
    refine ⟨fun j mj => ?_, fun k e => by cases e; exact known rfl ok.1⟩
    obtain ⟨x, u⟩ := all rfl ok.1 j mj
    simp only [State.share, (mem_sdiff.1 mj).1, if_true, Option.isSome_map, List.find?_isSome]
    exact ⟨_, u, by simp⟩
  | reshare S key ρ =>
    refine ⟨fun j mj => ?_, fun k e => by cases e; exact known rfl ok.1⟩
    obtain ⟨x, u⟩ := all rfl ok.1 j mj
    simp only [State.share, (mem_sdiff.1 mj).1, if_true, Option.isSome_map, List.find?_isSome]
    exact ⟨_, u, by simp⟩
theorem count_cons {L : List (Dig × Task G × Root G)} {rid t root} (n : L.lookup rid = none) (P : Task G → Prop) :
    {x | ∃ t' r, P t' ∧ ((rid, t, root) :: L).lookup x = some (t', r)}.ncard = {x | ∃ t' r, P t' ∧ L.lookup x = some (t', r)}.ncard + if P t then 1 else 0 := by
  have out : rid ∉ {x | ∃ t' r, P t' ∧ L.lookup x = some (t', r)} := fun ⟨_, _, _, e⟩ => by rw [n] at e; cases e
  split_ifs with c
  · rw [← Set.ncard_insert_of_notMem out]
    refine congrArg _ (Set.ext fun x => ?_)
    by_cases e : x = rid
    · subst e; simp [c]
    · simp only [Set.mem_setOf_eq, lookup_ne e, Set.mem_insert_iff, e, false_or]
  · refine congrArg _ (Set.ext fun x => ?_)
    by_cases e : x = rid
    · subst e; exact iff_of_false (fun ⟨_, _, u, v⟩ => by rw [lookup_at] at v; cases v; exact c u) out
    · simp only [Set.mem_setOf_eq, lookup_ne e]
theorem gens_eq (L : List (Dig × Task G × Root G)) : {rid | ∃ ρ root, L.lookup rid = some (.keygen ρ, root)} = {x | ∃ t r, t.cap.1 = 0 ∧ L.lookup x = some (t, r)} :=
  Set.ext fun _ => ⟨fun ⟨_, r, e⟩ => ⟨_, r, rfl, e⟩, fun ⟨t, r, c, e⟩ => by cases t <;> first | exact ⟨_, r, e⟩ | cases c⟩
theorem moves_eq (L : List (Dig × Task G × Root G)) : {rid | ∃ S key ρ root, L.lookup rid = some (.reshare S key ρ, root)} = {x | ∃ t r, t.cap.1 = 2 ∧ L.lookup x = some (t, r)} :=
  Set.ext fun _ => ⟨fun ⟨_, _, _, r, e⟩ => ⟨_, r, rfl, e⟩, fun ⟨t, r, c, e⟩ => by cases t <;> first | exact ⟨_, _, _, r, e⟩ | cases c⟩
/-- A new identifier finds room under its cap. -/
theorem below_cap (h : w.Inv (m + 1)) {t rid} (n : w.B.roots.lookup rid = none) (ran : Ran w.S.log t rid) (cp : Caps w.S.log) : leaders w.z.1 t.cap.1 < t.cap.2 := by
  have lt {R S : Set Dig} (o : rid ∉ R) (i : rid ∈ S) (u : R ⊆ S) : R.ncard < S.ncard := Set.ncard_lt_ncard ⟨u, fun v => o (v i)⟩
  cases t with
  | batch => have := h.static.room.2.1; show leaders w.z.1 1 < G.maxBatches; omega
  | keygen ρ => exact (h.static.caps.1.trans_lt (lt (S := {rid | ∃ ρ, Ran w.S.log (.keygen ρ) rid}) (fun ⟨_, _, e⟩ => by rw [n] at e; cases e) ⟨ρ, ran⟩
      fun x ⟨ρ, _, e⟩ => ⟨ρ, (h.runs.roots _ _ _ e).2.2.1⟩)).trans_le cp.1
  | reshare S key ρ => exact (h.static.caps.2.trans_lt (lt (S := {rid | ∃ S key ρ, Ran w.S.log (.reshare S key ρ) rid}) (fun ⟨_, _, _, _, e⟩ => by rw [n] at e; cases e) ⟨S, key, ρ, ran⟩
      fun x ⟨S, key, ρ, _, e⟩ => ⟨S, key, ρ, (h.runs.roots _ _ _ e).2.2.1⟩)).trans_le cp.2
/-- The first process under an identifier starts the runs of the game. -/
theorem inv_rooted (hG : G.Ok) (h : w.Inv (m + 1)) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) (ran : Ran w.S.log o.t o.x.rid)
    (cp : Caps w.S.log) : ∃ roots d z root, roots.lookup o.x.rid = some (o.t, root) ∧
    (w.richer roots w.B.dealt w.B.base w.B.said d z w.u.sown w.used).Inv m ∧ ∀ (b : Books W) (c : Proc G), b.roots = w.B.roots → c.rid = o.x.rid → c.t = o.t →
      acts w.g (starting c) b w.σ = .pure ((⟨⟩, { b with roots := roots }), d, z, w.u, w.used) := by
  rcases e : w.B.roots.lookup o.x.rid with _ | ⟨t', root⟩
  swap
  · cases root_task h A a e
    refine ⟨_, w.d, w.z, root, e, h.mono (Nat.le_succ m), fun b c e₁ e₂ _ => ?_⟩
    rw [starting, acts_then _ (acts_get ..), if_neg (by rw [e₁, e₂, e]; simp), ← e₁]; exact acts_pure ..
  have hi := a.2.1
  have rm := h.static.room
  obtain ⟨res, new, d, same, td, sids, len, ld, at', all⟩ := game_start (g := w.g) (u := w.u) (used := w.used) hG h.static.tidy a.2.2.1 (shares_held h a hp).1
    (shares_held h a hp).2 ⟨by rw [Nat.mul_succ] at rm; omega, below_cap h e ran cp⟩
  let root : Root G := fun j => (res.lookup j).getD (.inr 0)
  have rt {j c} (u : root j = .inl c) : res.lookup j = some (.inl c) := by
    rcases v : res.lookup j with _ | y <;> simp only [root, v, Option.getD] at u
    · cases u
    · rw [u]
  have gr : Extends w.B.roots ((o.x.rid, o.t, root) :: w.B.roots) := .cons fun _ v => by rw [e] at v; cases v
  have split {rid y} (v : ((o.x.rid, o.t, root) :: w.B.roots).lookup rid = some y) : rid = o.x.rid ∧ y = (o.t, root) ∨ rid ≠ o.x.rid ∧ w.B.roots.lookup rid = some y := by
    by_cases c : rid = o.x.rid
    · subst c; rw [lookup_at] at v; cases v; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨c, (lookup_ne c).symm.trans v⟩
  have cop {r₁ p k} (mi : Copy w.z r₁ p k) : Copy ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2) r₁ p k := by
    unfold Copy at mi ⊢; split at mi
    · obtain ⟨l, a', ha, rest⟩ := mi
      exact ⟨l, a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, rest⟩
    all_goals exact mi
  have mir {r₁ t₁ κ sp p k} (mi : Mirror w.z r₁ t₁ κ sp p k) : Mirror ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2) r₁ t₁ κ sp p k := by
    unfold Mirror OnBytes.Core.Mirror at mi ⊢; split at mi
    · obtain ⟨l, a', ha, rest⟩ := mi
      exact ⟨l, a', (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, rest⟩
    all_goals exact mi
  have caps := h.static.caps
  refine ⟨_, d, ({ w.z.1 with runs := w.z.1.runs ++ new }, w.z.2), root, lookup_at, h.more A gr (.refl _) (.refl _) (.refl _) rfl (List.Subset.refl _) td
    ⟨by simp only [List.length_append]; rw [Nat.mul_succ] at rm; omega, by have := ld 1; dsimp only at this ⊢; split_ifs at this <;> omega, by have := rm.2.2; dsimp only; omega⟩ ?_
    h.static.sown (fun _ => .inl) (fun _ _ _ => .inl) (fun c p eq => ⟨fun _ _ _ _ _ => mir, fun _ _ => cop, fun o' root' dl => ⟨cop dl.1, fun a' ha => dl.2 a' ?_⟩⟩) (fun _ _ _ => .inl) h.runs.dealt
    (fun rid t' root' v => ?_) (fun rid x v => gr _ _ (h.runs.sids rid x (sids ▸ v))) fun rid t₁ r₁ j rid' t₂ r₂ j' c v v' u u' => ?_, fun b c e₁ e₂ e₃ => ?_⟩
  · rw [gens_eq, moves_eq] at caps ⊢
    rw [count_cons e, count_cons e]
    have l₀ := ld 0; have l₂ := ld 2
    simp only [eq_comm (a := o.t.cap.1)]
    exact ⟨l₀.trans (Nat.add_le_add_right caps.1 _), l₂.trans (Nat.add_le_add_right caps.2 _)⟩
  · obtain ⟨_, _, _, _, a₁, a₂, -⟩ := h.runs.base c.1 c.2 p eq
    exact (List.getElem?_append_left ((h.runs.roots _ _ _ a₁).2.2.2.1 _ _ a₂)).symm.trans ha
  · rcases split v with ⟨rfl, u⟩ | ⟨-, u⟩
    · cases u
      obtain ⟨n, -, -, nr, -⟩ := a.named
      obtain ⟨c, hc⟩ := all i (mem_sdiff.2 ⟨a.2.2.2.1, hi⟩)
      refine ⟨⟨n, nr⟩, a.2.2.1, ran, fun j c u => (List.getElem?_eq_some_iff.1 (at' j c (rt u)).2).1, fun j mj => ?_, fun T u => ?_⟩
      · obtain ⟨c, u⟩ := all j mj; exact ⟨c, by simp [root, u], fun _ => (at' j c u).2⟩
      · have mi : i ∈ o.t.parties ∪ o.t.receivers := a.2.2.2.1
        exact ((h.static.tidy.tables _ (lookup_mem u) i c (by simp only [sidOf, mi, if_true, root, hc, Option.getD_some])).not_ge (at' _ _ hc).1).elim
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.runs.roots _ _ _ u
    refine ⟨a₁, a₂, a₃, fun j c u => (a₄ j c u).trans_le (by simp), fun j mj => ?_, a₆⟩
    obtain ⟨c, u₁, u₂⟩ := a₅ j mj
    exact ⟨c, u₁, fun n => (List.getElem?_append_left (a₄ j c u₁)).trans (u₂ n)⟩
  · rcases split v with ⟨rfl, y⟩ | ⟨-, y⟩ <;> rcases split v' with ⟨rfl, y'⟩ | ⟨-, y'⟩
    · cases y; cases y'
      have := (at' _ _ (rt u)).2.symm.trans (at' _ _ (rt u')).2
      exact ⟨rfl, congrArg (·.party) (Option.some.inj this)⟩
    · cases y; exact (((h.runs.roots _ _ _ y').2.2.2.1 _ _ u').not_ge (at' _ _ (rt u)).1).elim
    · cases y'; exact (((h.runs.roots _ _ _ y).2.2.2.1 _ _ u).not_ge (at' _ _ (rt u')).1).elim
    · exact h.runs.once _ _ _ _ _ _ _ _ _ y y' u u'
  · rw [starting, acts_then _ (acts_get ..), if_pos (by rw [e₁, e₂, e]; rfl), e₃, acts_then _ (acts_lifts _ _ same), e₁, e₂]; exact acts_set ..
/-- The first process of a party under an identifier gives its run the reply to round 1. -/
theorem inv_replied (hG : G.Ok) (sd : Sound w.g) (h : w.Inv m) (A : w.s.seen.Apart) (a : w.At i o o.x.th []) (hp : i ∈ o.t.parties) {root}
    (rt : w.B.roots.lookup o.x.rid = some (o.t, root)) : ∃ dealt base d z used, dealt.lookup (o.x.rid, i) = some (dealtAt W w.g w.K o) ∧
      (w.richer w.B.roots dealt base w.B.said d z w.u.sown used).Inv m ∧
      ∀ (b : Books W) (c : Proc G), b.roots = w.B.roots → b.dealt = w.B.dealt → b.base = w.B.base → c.sown i = o.x →
        acts w.g (firstReply i c fun j => if isBatch o.t ∧ j ∈ G.corrupt then some (lined w.g w.K o j) else none) b w.σ =
          .pure ((⟨⟩, { b with dealt := dealt, base := base }), d, z, w.u, used) := by
  obtain rfl := a.1
  have hi := a.2.1
  rcases e : w.B.dealt.lookup (o.x.rid, o.x.i) with _ | y
  swap
  · obtain ⟨q, eq⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (by rw [e]; rfl))
    obtain ⟨o', root', v, H, -, -, a₃, a₄, a₅, -⟩ := h.runs.base _ _ _ eq
    obtain ⟨et, es⟩ := a₃.rid A a a₄
    refine ⟨_, _, w.d, w.z, w.used, by rw [a₅, dealt_congr et a₃.1 a₄ fun b => ⟨((es rfl).2.2.2 (et ▸ b)).1, (es rfl).2.2.1⟩], h, fun b c e₁ e₂ e₃ e₅ => ?_⟩
    have r : c.rid = o.x.rid := by rw [← e₅]; rfl
    cases b; dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
    rw [firstReply, acts_then _ (acts_get ..), r]; simp only [rt, e]; exact acts_pure ..
  obtain ⟨⟨n, nr⟩, -, -, below, fr, tb⟩ := h.runs.roots _ _ _ rt
  obtain ⟨no, rn, fr⟩ := fr o.x.i (mem_sdiff.2 ⟨a.mem, hi⟩)
  let kr : Bool := ¬ o.t matches .batch ..
  have ek : kr = !isBatch o.t := by simp only [kr]; generalize o.t = t; cases t <;> rfl
  let rounds : Bool := o.x.i ∈ o.t.rounders ∧ ¬ kr
  obtain ⟨y, d, z, mv, ey, moved, td, z₂, sids, tb', tabs, mi⟩ := game_first (W := W) (K := w.K) (u := w.u) (used := w.used) (rounds := rounds) hG h.static.tidy
    ⟨a.2.2.1, a.mem, hi⟩ ek rn below (fr e) tb (fun x u => by cases rt.symm.trans (h.runs.sids _ _ u); rfl) rfl
  have nb : w.B.base.lookup (o.x.rid, o.x.i) = none := Option.not_isSome_iff_eq_none.1 fun u => by have := (h.runs.dealt _).2 u; rw [e] at this; cases this
  have known {o' v H} (a' : w.At o.x.i o' v H) (k : w.Known o') (e₂ : o'.x.rid = o.x.rid) : False := by
    have := k.1 (by rw [a'.1, (a'.rid A a e₂).1]; exact hp); rw [a'.1, e₂, e] at this; cases this
  have other {rid t' root' j} (u : w.B.roots.lookup rid = some (t', root')) {c} (v : root' j = .inl c) (n : (rid, j) ≠ (o.x.rid, o.x.i)) : some c ≠ some no := fun y => by
    cases y; obtain ⟨rfl, rfl⟩ := h.runs.once _ _ _ _ _ _ _ _ _ u rt v rn; exact n rfl
  have rm := h.static.room
  refine ⟨((o.x.rid, o.x.i), dealtAt W w.g w.K o) :: w.B.dealt, ((o.x.rid, o.x.i), ⟨no, rounds, none, false, none, 0⟩) :: w.B.base, d, z,
    if kr then (o.x.i, o.x.s, o.x.rid) :: w.used else w.used, lookup_at,
    h.more A (.refl _) (.cons fun _ u => by rw [e] at u; cases u) (.refl _) (.refl _) z₂ moved.tags td
      (by have := moved.len; have := moved.leads 1; rw [z₂]; omega) ⟨(moved.leads 0).trans h.static.caps.1, (moved.leads 2).trans h.static.caps.2⟩
      h.static.sown (fun x u => ?_) (fun _ _ _ => .inl) (fun c q eq => ?_) (fun rid j q eq => ?_) (fun c => ?_)
      (fun rid t' root' u => ?_) (fun rid x u => ?_) h.runs.once, fun b c e₁ e₂ e₃ e₅ => ?_⟩
  rotate_right
  · have r : c.rid = o.x.rid := by rw [← e₅]; rfl
    rw [firstReply, acts_then _ (acts_get ..), r, e₁, rt, e₂, e]
    simp only [rn]
    rw [show Proc.sown c o.x.i = o.x from e₅]
    refine Eq.trans (acts_then (a := (y, none)) (b' := b) _ (acts_lift _ mv)) ?_
    dsimp only; rw [ey, e₃]; exact acts_set ..
  · split_ifs at u
    exacts [(List.mem_cons.1 u).elim (fun u => .inr ⟨_, n, by rw [u]; exact nr⟩) .inl, .inl u]
  · obtain ⟨_, _, _, _, a₁, a₂, -⟩ := h.runs.base c.1 c.2 q eq
    have ne := other a₁ a₂ fun u => by rw [show c = (o.x.rid, o.x.i) from u, nb] at eq; cases eq
    exact ⟨fun _ _ _ _ _ mi => mi.moved moved (fun _ => ne) nofun, fun _ _ mi => mi.moved moved (fun _ => ne) nofun, fun _ _ dl => dl.moved moved ne nofun⟩
  · by_cases c : (rid, j) = (o.x.rid, o.x.i)
    swap; · exact .inl ((lookup_ne c).symm.trans eq)
    cases c; rw [lookup_at] at eq; cases eq
    have sn := sent_nil (W := W) (g := w.g) (K := w.K) a.2.2.1 a.mem
    refine .inr ⟨rfl, o, root, o.x.th, [], rt, rn, a, rfl, lookup_at, by simp [rounds, ek, and_comm], fun _ => ⟨.inl rfl, sn, ?_, fun v' o' H' a' e' ne op _ => ?_, ?_⟩⟩
    · refine Option.not_isSome_iff_eq_none.1 fun u => ?_
      have := ((sn.stage a.2.2.1 a.mem).2.2.2.2.2.2.2.2.2.2.2.2.1 u).2
      unfold writeK at this; split at this <;> cases this
    · obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 (op.resolve_left ne).1
      obtain ⟨o₀, r₀, H₀, b₁, -, b₃, -⟩ := h.records.view _ _ _ u
      obtain ⟨rfl, -⟩ := At.same A h.static.seen b₁ a'
      exact (known b₁ b₃ e').elim
    · by_cases bt : isBatch o.t
      · rw [if_neg (not_not.2 bt)]; rw [if_pos bt] at mi
        exact (if_neg Bool.false_ne_true).mpr ⟨fun f v₀ o' th' H' c ts msg b n e' => known b.1 (h.known A b.1 b.2.2.2.2.2.2.2.1) e', mi⟩
      · rw [if_pos bt]; rw [if_neg bt] at mi
        exact ⟨⟨rfl, kept_nil.2 fun n => Option.not_isSome_iff_eq_none.1 fun u => by have := h.names.tail _ _ _ u; rw [e] at this; cases this⟩, (if_pos rfl).mpr mi⟩
  · by_cases u : c = (o.x.rid, o.x.i)
    · subst u; simp
    · rw [lookup_ne u, lookup_ne u]; exact h.runs.dealt c
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.runs.roots _ _ _ u
    refine ⟨a₁, a₂, a₃, moved.len ▸ a₄, fun j mj => ?_, ?_⟩
    · obtain ⟨c, u₁, u₂⟩ := a₅ j mj
      refine ⟨c, u₁, fun n => ?_⟩
      have ne : (rid, j) ≠ (o.x.rid, o.x.i) := fun y => by rw [y, lookup_at] at n; cases n
      rw [lookup_ne ne] at n
      exact (moved.early _ (other u u₁ ne)).trans (u₂ n)
    · by_cases c : rid = o.x.rid
      · subst c; cases rt.symm.trans u; exact tb'
      · intro T v; rw [Option.mem_def, tabs _ fun y => c (congrArg (·.2.2) y)] at v; exact a₆ T v
  · rw [sids] at u
    by_cases c : rid = o.x.rid
    · subst c; rw [lookup_at] at u; cases u; exact rt
    · exact h.runs.sids _ _ ((lookup_ne c).symm.trans u)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.First
