import Refine.Seed.Proof.BatchTop.Machine.Deal
import Refine.Seed.Proof.BatchTop.TwinsRead
import Refine.Seed.Proof.BatchTop.TwinsRound

/-! # What a member reads of a delivery, on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st}

section Bodies
variable {H H' : Calls}
theorem digestsOf_same (hp : H.S.part [] = H'.S.part []) (l : List Dig) :
    Batch.digestsOf H st l = Batch.digestsOf H' st l := by
  funext j; simp only [Batch.digestsOf, Session.digestsOf, hp]
/-- A body follows from the check of keys, the digest of no part, the parties left out and, after the decision, the
squares. -/
theorem body_fst (hv : H.S.kemValid = H'.S.kemValid) (hp : H.S.part [] = H'.S.part []) {π : Process}
    {u u' : Member F (types st)} (ho : u.out = u'.out) {s : Step} (hs : s.noted ∨ u.squares = u'.squares) (l x) :
    (bodyOf H st π u s l x).1 = (bodyOf H' st π u' s l x).1 := by
  by_cases g : s = .spread ∧ x.parts.length = st.n.val
  · rw [g.1, Batch.Proof.spread_fst g.2, Batch.Proof.spread_fst g.2, digestsOf_same hp]
  unfold bodyOf
  dsimp only
  rw [Batch.Proof.active_congr ho, digestsOf_same hp, hv]
  cases s <;> dsimp only
  case deal => cases (if x.parts.length = st.n.val then unpackF x.body ((3 * st.f.val + 1) * 36) else none) <;> rfl
  case spread => rw [if_pos fun k => g ⟨rfl, k⟩, if_pos fun k => g ⟨rfl, k⟩]
  case gatherKeys => rw [hs.resolve_left (by decide)]
theorem inbox_alike {H K : Log.Calls} (hp : H.post = K.post) (hv : H.verify = K.verify) (n keys run step r b) (l : F) :
    ((Log.posts H n keys run step r b).bind (Log.inbox b · l)).map strip =
      ((Log.posts K n keys run step r b).bind (Log.inbox b · l)).map strip := by
  unfold Log.posts
  rcases Log.entriesFrom b 0 with _ | es
  · rfl
  have e : Log.Proof.seen H n keys run step = Log.Proof.seen K n keys run step :=
    SessionTop.Proof.Machine.seen_same (fun _ _ _ => by rw [hp]) fun _ _ _ _ => by rw [Log.signedBy, hv, Log.signedBy]
  exact (Log.Proof.inbox_strip l).trans (e ▸ (Log.Proof.inbox_strip l).symm)
end Bodies

section Down
variable {T : Posts} {Nm : Names st} {y : Y G} {known : List (Part F (τ G))} {m μ : Member F (τ G)} {t : Trail} {j : F}
/-- The known parts do not bear on the bodies that a member reads. -/
theorem down_known : down y.2.2.1 T Nm known m t j = down y.2.2.1 T Nm [] m t j := by
  have e : ∀ s i x, (bodyOf (reading y.2.2.1 T known m) st (proc G j) (bare m) s i x).1 =
      (bodyOf (reading y.2.2.1 T [] m) st (proc G j) (bare m) s i x).1 := fun s i x =>
    body_fst rfl (Twins.part_nil.trans Twins.part_nil.symm) rfl (.inr rfl) i x
  unfold down
  simp only [e]
/-- Any calls of the game read a noted step's body alike, in any state of the batch. -/
theorem body_is {K J ρ jk sk} {H : Calls} (e : H = callsOf T Nm K μ y J ρ jk sk j) {u : Member F (types st)}
    (ho : u.out = m.out) {s : Step} (hs : s.noted ∨ u.squares = m.squares) (l : F) {x x' : Log.Message}
    (hx : strip x = strip x') : (bodyOf H st (proc G j) u s l x).1 = bodyA T y m j s l x' := by
  have h1 : x.id = x'.id := congrArg (·.id) hx
  have h2 : x.parts = x'.parts := congrArg (·.parts) hx
  have h3 : x.body = x'.body := congrArg (·.body) hx
  rw [Batch.Proof.body_congr h1 h2 h3]
  exact body_fst (H' := reading y.2.2.1 T [] m) (u' := bare m) (valid_is e) ((part_nil e).trans Twins.part_nil.symm) ho hs l x'
theorem ctxDown_inj {k k' : Ctx (τ G)} (h : Own m k) (h' : Own m k') (e : ctxDown Nm m k = ctxDown Nm m k') : k = k' := by
  cases k <;> cases k' <;> simp only [ctxDown, reduceCtorEq] at e
  · rw [h _ rfl, h' _ rfl]
  · exact congrArg Ctx.run (congrArg Prod.fst (Ctx.run.inj e))
  · rw [Ctx.counted.inj e]
  · rw [Ctx.go.inj e]
  · rfl
theorem bodyUp_step (h : In (frame G).toCore Dig → Dig) (d : Dig) (s : Step) (l : F) (x : Log.Message) :
    (bodyUp h d l (bodyA T y m j s l x)).step = s := by
  rw [Twins.bodyUp_step, bodyA, Twins.bodyOf_step]
end Down

namespace Setting
variable {S : Setting G}

theorem H_eq (S : Setting G) : ∃ ρ, S.H = callsOf S.T S.Nm (fresh S.T S.Nm S.vk S.j S.b S.y S.g ++ S.g.known) S.m S.y
    ((host S.y).listed S.m S.i) ρ (junk S.T S.Nm S.vk S.j S.b S.y S.g) S.sk S.j := ⟨_, rfl⟩
theorem d_out : S.d.out = S.m.out := rfl
theorem active_d : activeOf st S.d = S.A := rfl
/-- With every party exposed, the game's filter drops nothing. -/
theorem unfiltered_eq : (host S.y).filtered (unfiltered S.g.σ) S.i = S.i := by
  exact Twins.filtered_inbox _
theorem out_open (live : ¬ Closed S.vk S.j S.g.σ) : (host S.y).out (unfiltered S.g.σ) S.j S.i = S.out := by
  simp only [Closed, not_or, not_not] at live
  unfold Host.out
  dsimp only
  rw [unfiltered_eq]
  refine if_pos ⟨SessionTop.Proof.Machine.in_sdiff.2 (mem_sdiff.1 live.1), live.2.1, ?_⟩
  by_contra k
  exact live.2.2.1 ⟨not_not.1 fun a => k (.inl a), fun a => k (.inr a)⟩
theorem outcome_eq (live : ¬ Closed S.vk S.j S.g.σ) : outcome S.T S.Nm S.vk S.j S.b S.y S.g =
    if S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none then .broken else
      match S.out with | none => .stays | some (m', o) => .moves m' o := by
  unfold outcome
  rw [if_neg live, out_open live]
  rfl
theorem outcome_moves {m' o} (h : outcome S.T S.Nm S.vk S.j S.b S.y S.g = .moves m' o) :
    ¬ Closed S.vk S.j S.g.σ ∧ ¬ (S.m.last ≠ none ∧ Log.entriesFrom S.b 0 = none) ∧ S.out = some (m', o) := by
  have live : ¬ Closed S.vk S.j S.g.σ := fun c => by
    rw [outcome, if_pos c] at h; cases h
  rw [outcome_eq live] at h
  split_ifs at h with a
  refine ⟨live, a, ?_⟩
  generalize S.out = u at h
  rcases u with _ | ⟨_, _⟩
  · cases h
  · cases h; rfl
/-- A round makes parts only as it deals or replays. -/
theorem fresh_nil (h : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal) : fresh S.T S.Nm S.vk S.j S.b S.y S.g = [] := by
  unfold fresh
  dsimp only
  rw [if_neg h.2]
  split
  · rename_i m' o e
    have k := ((Twins.round_keeps (outcome_moves e).2.2).2 o rfl).resolve_right fun a => h.1 a.1
    rw [made, k]
    exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  · rfl
theorem junk_none (h : S.m.last ≠ some .reveal) : junk S.T S.Nm S.vk S.j S.b S.y S.g = fun _ => none := by
  funext l
  exact if_neg h
theorem P_active {s l x} (h : S.P s l = some x) : l ∈ S.A ∧ Reads S.m s := by
  unfold P postAt at h
  split_ifs at h with a
  exact ⟨Batch.Proof.postOf_active h, a⟩
theorem P_bytes (hb : Bytes S.b) {s l x} (h : S.P s l = some x) : Bytes x.body ∧ ∀ p ∈ x.part, Bytes p := by
  unfold P postAt postOf at h
  split_ifs at h
  obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨ps, -, h1⟩ := Option.bind_eq_some_iff.1 h0
  have := SessionTop.Proof.Machine.inbox_bytes hb h1
  split
  · exact ⟨nofun, this.2⟩
  · exact this

theorem apply_ite_congr {α β : Type} {p : Prop} {i i' : Decidable p} {g : α → β} {a a' : Option α}
    (h : a.map g = a'.map g) : (@ite _ p i a none).map g = (@ite _ p i' a' none).map g := by
  by_cases c : p
  · rw [if_pos c, if_pos c, h]
  · rw [if_neg c, if_neg c]

variable (f : S.Fine)
include f
theorem j_party : S.j ∈ committee st := by
  have := f.live
  simp only [Closed, not_or, not_not] at this
  exact (mem_sdiff.1 this.1).1
theorem many (h : S.m.last ≠ none) : Many st S.A := by
  refine ⟨sdiff_subset, ?_⟩
  have h1 := le_card_sdiff S.m.out (committee st)
  have h2 := (f.good.joined h).2.1
  have h3 : #(committee st) = st.n.val := by
    rw [Batch.Proof.committee_eq f.ok.2.1.2.1, Session.Proof.card_committee f.ok.2.1.2.1]
  unfold A; omega
/-- Under one digest of the context, both sides read the same posts, up to their parts. -/
theorem posts_alike {s} (hs : Reads S.m s) {k : Ctx (types st)} {k' : Ctx (τ G)}
    (hk : contextOf st k = contextOf st (ctxDown S.Nm S.m k')) (l : F) :
    (postOf S.H st S.π S.d S.c S.b k s l).map strip =
      (postAt S.h S.T S.Nm S.vk S.g.known S.m S.j S.b k' s l).map strip := by
  obtain ⟨ρ, e⟩ := S.H_eq
  unfold postAt postOf
  rw [if_pos hs, f.keys, hk, toCalls_is e]
  refine apply_ite_congr ?_
  have c : ∀ o : Option Log.Message, (o.map fun x => if number s ∉ [18, 20, 25] ∧ x.parts ≠ [] then
      { x with body := [] } else x).map strip = (o.map strip).map fun x =>
        if number s ∉ [18, 20, 25] ∧ x.parts ≠ [] then { x with body := [] } else x := fun o => by
    rcases o with _ | x
    · rfl
    · simp only [Option.map_some, strip]; split <;> rfl
  rw [c, c]
  exact congrArg (Option.map _) (inbox_alike (by rfl) (by rfl) ..)
theorem posts_same (h : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal) {s} (hs : Reads S.m s) {k : Ctx (types st)}
    {k' : Ctx (τ G)} (hk : contextOf st k = contextOf st (ctxDown S.Nm S.m k')) (l : F) :
    postOf S.H st S.π S.d S.c S.b k s l = postAt S.h S.T S.Nm S.vk S.g.known S.m S.j S.b k' s l := by
  obtain ⟨ρ, e⟩ := S.H_eq
  rw [fresh_nil h, List.nil_append] at e
  unfold postAt postOf
  rw [if_pos hs, f.keys, hk, toCalls_is e]
  rfl
/-- At a step that reads parts, a part that came has its digest among n, unless two heads clash. -/
theorem fitted (hc : ¬ Clashes S.H st (ground G) S.π S.d S.c S.t S.b) {s} (hl : S.m.last = some s)
    (hs : number s ∈ [18, 20, 25]) {l x p} (hx : S.PA s l = some x) (hp : x.part = some p) :
    x.parts.length = st.n.val ∧ Batch.digestsOf S.H st x.parts S.j = S.H.S.part p := by
  have no : ¬ Log.Clash S.H.S.toCalls (contextOf st (S.KA s)) l.val S.b x.id := fun k =>
    hc ⟨s, hl, hs, l, x, hx, by rw [hp]; rfl, k⟩
  unfold PA postOf at hx
  split_ifs at hx
  obtain ⟨u, h0, e⟩ := Option.map_eq_some_iff.1 hx
  rw [if_neg fun a => a.1 hs] at e
  subst e
  obtain ⟨ps, e, h1⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨-, -, c1, -, c2, -⟩ :=
    (Session.Proof.log_claim.2.2.2.1 S.H.S.toCalls _ S.c.keys _ _ S.π.me _ f.bytes _ e).2.2 l u h1
  have g := (c2 p hp).resolve_right no
  refine ⟨?_, ?_⟩
  · rcases c1 with c1 | c1
    · exact c1.2.resolve_left fun k => by simp [List.length_eq_zero_iff.1 k] at g
    · rw [c1.2.2.1.resolve_right no] at hp; cases hp
  · unfold Batch.digestsOf Session.digestsOf
    rw [if_pos (List.mem_toFinset.1 (j_party f)), List.getD_eq_getElem?_getD]
    exact congrArg (Option.getD · _) g
end Setting

end Refine.Seed.BatchTop.Proof.Machine
