import Refine.Seed.Proof.BatchTop.Carries.Learn
import Refine.Seed.Proof.BatchTop.Carries.Mix

/-! # The wrapper reads a delivery as the machine does, once it knows the digests that the reading needs -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)
open _root_.Seed.Phase (catchUp_lift)

theorem posts_congr {H H' : Log.Calls} {n keys run step r} {b : List ℕ} (hv : H'.verify = H.verify)
    (h : ∀ e ∈ (Log.entriesFrom b 0).getD [], ((Log.within b e.head).getD 0 0 = step →
      H'.post run (e.sender % 256) (Log.within b e.head) = H.post run (e.sender % 256) (Log.within b e.head)) ∧
      H'.part (Log.within b e.part) = H.part (Log.within b e.part)) :
    Log.posts H' n keys run step r b = Log.posts H n keys run step r b := by
  unfold Log.posts
  rcases he : Log.entriesFrom b 0 with _ | es
  · rfl
  rw [he, Option.getD_some] at h
  have : es.filterMap (Log.accept H' n keys run step r b) = es.filterMap (Log.accept H n keys run step r b) :=
    List.filterMap_congr fun e hm => by
      unfold Log.accept Log.signedBy
      dsimp only
      by_cases c : (Log.within b e.head).getD 0 0 = step
      · rw [(h e hm).1 c, (h e hm).2, hv]
      · rw [if_neg fun a => c a.2.1, if_neg fun a => c a.2.1]
  rw [Option.map_some, Option.map_some, this]
theorem bodyOf_same {H H' : Calls} {st : setup.Setup} (h1 : H'.S.part [] = H.S.part []) (h2 : H'.S.kemValid = H.S.kemValid) :
    bodyOf H' st = bodyOf H st := by
  funext π m s i x
  unfold bodyOf digestsOf Session.digestsOf
  rw [h1, h2]

open _root_.Seed.Phase (Types Shares decoded trueDeal trueSlices) in
theorem lifts {τ : Types} (q : Plan F τ) (a : F → Shares F τ) (b : τ.V → F) (m : Member F τ) :
    context q (lift a b m) = context q m ∧ recorded q (lift a b m) = recorded q m ∧ nameOf q (lift a b m) = nameOf q m ∧
    runOf q (lift a b m) = runOf q m ∧ frameOf q (lift a b m) = frameOf q m ∧ countedOf q (lift a b m) = countedOf q m ∧
    view q (lift a b m) = view q m ∧ seedsIn q (lift a b m) = seedsIn q m ∧ decoded q (lift a b m) = decoded q m ∧
    active q (lift a b m) = active q m ∧ joinsIn q (lift a b m) = joinsIn q m ∧
    (∀ H : _root_.Seed.Phase.Tables F τ, trueDeal q H (lift a b m) = trueDeal q H m ∧ trueSlices q H (lift a b m) = trueSlices q H m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem fields {τ : _root_.Seed.Phase.Types} (a : F → _root_.Seed.Phase.Shares F τ) (b : τ.V → F) (m : Member F τ) :
    (lift a b m).last = m.last ∧ (lift a b m).held = m.held ∧ (lift a b m).squares = m.squares ∧
    (lift a b m).seen = m.seen ∧ (lift a b m).found = m.found ∧ (lift a b m).went = m.went := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {st : setup.Setup} {G : Given st} {h h' : In (frame G).toCore Dig → Dig} {T : Posts} {Nm : Names st}
  {vk : Holder → Vk} {y y' : Y G} {known : List (Part F (τ G))} {m : Member F (τ G)} {t : Trail} {j : F} {b : List ℕ}

/-! ## Points are not read -/

section Lift
variable {u : F → _root_.Seed.Phase.Shares F (τ G)} {v : (τ G).V → F}
theorem reading_lift : reading h T known (lift u v m) = reading h T known m := rfl
theorem postAt_lift : postAt h T Nm vk known (lift u v m) j b = postAt h T Nm vk known m j b := rfl
theorem gotUp_lift : gotUp h T known (lift u v m) j = gotUp h T known m j := rfl
theorem inboxAt_lift : inboxAt h T Nm vk known (lift u v m) t j b = inboxAt h T Nm vk known m t j b := by
  unfold inboxAt
  rw [postAt_lift, gotUp_lift]
theorem contexts_lift : contexts T Nm vk known (lift u v m) t j b y = contexts T Nm vk known m t j b y := by
  funext s
  unfold contexts
  simp only [inboxAt_lift, catchUp_lift, lifts, fields]
theorem inbox_lift : inbox T Nm vk known (lift u v m) t j b y = inbox T Nm vk known m t j b y := by
  unfold inbox
  rw [inboxAt_lift, contexts_lift]
theorem listed_lift (g : Host F (τ G)) (i) : g.listed (lift u v m) i = g.listed m i := by
  unfold Host.listed
  rw [catchUp_lift, ← apply_ite (lift u v)]
  rfl
theorem wants_lift : wants T Nm vk known (lift u v m) t j b y = wants T Nm vk known m t j b y := by
  unfold wants Host.tablesOf
  have e1 : postIn (G := G) y.2.2.1 (lift u v m) = postIn y.2.2.1 m := rfl
  have e2 : partIn known (lift u v m) = partIn known m := rfl
  have e3 : ctxDown Nm (lift u v m) = ctxDown Nm m := rfl
  simp only [inbox_lift, contexts_lift, catchUp_lift, listed_lift, ← apply_ite (lift u v), lifts, fields, e1, e2, e3]
end Lift

/-! ## Digests -/

variable (h h') in
/-- The marks agree. -/
structure Marked : Prop where
  none : h' (.part none) = h (.part none)
  failing : h' (.part (some (failing G))) = h (.part (some (failing G)))
  bare : h' (.slice .none) = h (.slice .none)
  zero : h' (.slice (some 0)) = h (.slice (some 0))
variable (h h' known m b) in
/-- The digests of the parts in the delivery agree. -/
def Parted : Prop := ∀ e ∈ (Log.entriesFrom b 0).getD [],
  h' (partIn known m (Log.within b e.part)) = h (partIn known m (Log.within b e.part))
variable (h h' m b) in
/-- The digests of the dealings in the delivery agree under the context c. -/
def Headed (c : Dig) : Prop := ∀ e ∈ (Log.entriesFrom b 0).getD [],
  ∀ a ∈ postIn h m c (e.sender % 256) (Log.within b e.head), h' a = h a

theorem partIn_nil : partIn known m [] = .part none := by simp [partIn, partUp]
theorem postIn_eq (k : Marked h h') : postIn h' m = postIn h m := by
  funext c j head
  unfold postIn
  rw [k.none]
theorem post_eq (k : Marked h h') {known' c i head} (e : ∀ a ∈ postIn h m c i head, h' a = h a) :
    (reading h' T known' m).S.post c i head = (reading h T known m).S.post c i head := by
  show ((postIn h' m c i head).map h').getD _ = ((postIn h m c i head).map h).getD _
  rw [postIn_eq k]
  rcases p : postIn h m c i head with _ | a
  · rfl
  · exact e a p
theorem postIn_deal {c i head a} (e : a ∈ postIn h m c i head) : head.getD 0 0 = 18 := by
  unfold postIn at e
  dsimp only at e
  split_ifs at e with k
  · exact k.2
  · cases e
theorem postAt_eq (k : Marked h h') (p : Parted h h' known m b) {c s}
    (e : s = .deal → Headed h h' m b (contextOf st (ctxDown Nm m c))) :
    postAt h' T Nm vk known m j b c s = postAt h T Nm vk known m j b c s := by
  funext i
  unfold postAt postOf
  rw [posts_congr (H := (reading h T known m).S.toCalls) (H' := (reading h' T known m).S.toCalls) rfl fun x hx =>
    ⟨fun a => post_eq k fun w hw => e (Batch.Proof.number_inj (a.symm.trans (postIn_deal hw))) x hx w hw, p x hx⟩]
theorem bodyUp_eq (k : Marked h h') : bodyUp h' = bodyUp h := by
  have : sliceUp h' = sliceUp h := by funext d; unfold sliceUp; rw [k.none, k.failing, k.bare]
  funext d i u
  cases u <;> simp only [bodyUp, this, k.failing, k.bare]
theorem gotUp_eq (k : Marked h h') : gotUp h' T known m j = gotUp h T known m j := by
  funext s i x
  unfold gotUp
  rw [bodyOf_same (H := reading h T known m) (H' := reading h' T known m)
    (by show h' (partIn known m []) = h (partIn known m []); rw [partIn_nil]; exact k.none) rfl, bodyUp_eq k, k.bare]
theorem postAt_unread {c s} (r : ¬ Reads m s) : postAt h T Nm vk known m j b c s = fun _ => none :=
  funext fun _ => if_neg r
theorem inboxAt_eq (k : Marked h h') (p : Parted h h' known m b) {c c' : Step → Ctx (τ G)} {s}
    (e : Reads m s → c' s = c s ∧ (s = .deal → Headed h h' m b (contextOf st (ctxDown Nm m (c s))))) :
    (inboxAt h' T Nm vk known m t j b c').1 s = (inboxAt h T Nm vk known m t j b c).1 s ∧
    (inboxAt h' T Nm vk known m t j b c').2 s = (inboxAt h T Nm vk known m t j b c).2 s := by
  unfold inboxAt
  dsimp only
  by_cases r : Reads m s
  · rw [(e r).1, postAt_eq k p (e r).2, gotUp_eq k]
    exact ⟨rfl, rfl⟩
  · simp only [postAt_unread r]
    exact ⟨rfl, rfl⟩

end Refine.Seed.BatchTop.Proof.Wrap
