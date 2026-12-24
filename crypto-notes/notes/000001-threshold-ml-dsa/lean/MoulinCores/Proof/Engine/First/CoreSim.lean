import MoulinCores.Proof.Engine.First.CoreSimHeld
import MoulinCores.Proof.Engine.SimLate
import SeedEngine.Lemmas.Main

/-! # The two sides with late draws agree for all callers -/
noncomputable section
namespace MoulinCores.Run.CoreSide
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Core AfterMessage
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {s : F.Home C C'} {f : (F.setting C C').Func} {T T' : Tab (ZV F C C')} {c : F.Copy C C'} {W : Desk F.rings} {V : Vault p}
  {y' : Name → p.Party → Vec 5 Fq} {K : p.Party → F.Weights}

/-! ## Facts on the right side -/
theorem fine (vs : ValuesShown) (vl : ValuesLoose) (G : Given X) (R : Rel N X key ((s, f), T) ((c, W, V, y'), T')) : Fine c W := by
  obtain ⟨c, g, name⟩ := c
  obtain rfl : c = s.toFront := R.front
  have n : Names N s f name := R.names
  have S : Sound X 0 g T := R.copy
  have tw : Twin key.2.1 f g := R.twin
  have back {rid b} (e : g.records rid = some b) : ∃ B, f.records rid = some B ∧ RecRel B b := by
    rcases z : f.records rid with _ | B
    · cases e.symm.trans (tw.record_none z)
    · obtain ⟨b', e', k⟩ := tw.record z
      cases e.symm.trans e'; exact ⟨B, rfl, k⟩
  have run (j m k out) (a : s.runs j m = some k) (b : g.stand j m = .passed out) :
      ∃ rid b y, name k = some rid ∧ g.records rid = some b ∧ b.first = some (out.digest, y) := by
    have t := tw.stand j m
    rw [b] at t
    obtain ⟨-, -, o, rid, B, A, -, u | u | ⟨_, u⟩ | ⟨out', B', y, u, v, w⟩⟩ := n.runs.1 j m k a <;> rw [u] at t <;> try exact t.elim
    obtain ⟨b, e, z⟩ := tw.record v
    exact ⟨rid, b, y, A.2.1, e, by rw [← z.first, w, t.1]⟩
  refine ⟨R.desks.book, R.desks.tested, ⟨n.orders.1, n.orders.2, n.salts.trans tw.count⟩, fun k o e => ?_, fun rid rid' b b' e e' => ?_,
    fun rid b o e x fi => ?_, fun rid b o e x => ?_, fun j e => ?_, fun j k e => ?_, run, fun d k e => ?_, n.key.2.2⟩
  · obtain ⟨rid, B, A⟩ := n.named k o e
    obtain ⟨b, e', z⟩ := tw.record A.2.2.1
    obtain ⟨r, hr⟩ := n.request_at e
    obtain ⟨r₁, r₂, r₃, r₄⟩ := n.request k o r e hr
    obtain ⟨o', u, sz, -⟩ := R.sound.request rid B A.2.2.1
    obtain rfl := Sum.inl.inj (A.2.2.2.symm.trans u)
    refine ⟨⟨rid, b, A.2.1, e', z.x ▸ A.2.2.2⟩, r, hr, r₁, r₂, r₃, sz, fun a b h => ?_⟩
    unfold MoulinCores.Request.blockAt
    rcases hc : o.carried a b with _ | w
    · rw [((r₄ a h).2 b).1 hc]; rfl
    · obtain ⟨n', -, cr⟩ := ((r₄ a h).2 b).2 w hc
      rw [cr]; rfl
  · obtain ⟨o, x, -⟩ := S.request rid b e
    exact ⟨S.one_name e e', fun d y z u v => ((S.first rid b o d y e x u).2.2 rid' b' z e' v).symm⟩
  · obtain ⟨⟨d, y⟩, fi⟩ := Option.isSome_iff_exists.1 fi
    obtain ⟨B, e', k⟩ := back e
    have A := listed_of_first R G e' (k.x.trans x) (k.first.trans fi)
    have done := (S.first rid b o d y e x fi).1
    obtain ⟨o', u, -, q, -⟩ := S.request rid b e
    obtain rfl := Sum.inl.inj (x.symm.trans u)
    refine ⟨by rw [q]; exact (Depth.span_eq _).trans_le done.stage, S.known rid b e, done.born.1, List.mem_of_getElem? A.1, fun r z hr nw => ?_⟩
    have bt : z.batch = s.number o := by
      obtain ⟨i, -, h⟩ := nw
      split at h
      · obtain ⟨_, _, rfl⟩ := h; rfl
      all_goals subst h; rfl
    exact (R.desks.made z).2 ⟨o, rid, B, r, bt ▸ A, (R.sound.first rid B o d y e' (k.x.trans x) (k.first.trans fi)).1.born, bt ▸ hr, bt ▸ nw⟩
  · obtain ⟨o', u, -, q, -⟩ := S.request rid b e
    obtain rfl := Sum.inl.inj (x.symm.trans u)
    rw [q]; rfl
  · refine ⟨(S.salt j e).2.2.1, by_contra fun z => ?_, (S.salt j e).1⟩
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 z
    refine (n.runs.1 j _ k hk).2.1 ?_
    rw [← show f.count = g.count from tw.count]
    exact (R.sound.salt j (by rw [tw.salt]; exact e)).2.2.1
  · obtain ⟨out, res⟩ := Option.isSome_iff_exists.1 ((n.results j k).1.2 e)
    obtain ⟨-, m, hm, st⟩ := (n.results j k).2 out res
    have t := tw.stand j m
    rw [st] at t
    rcases z : g.stand j m with _ | _ | _ | _ | out' <;> rw [z] at t <;> try exact t.elim
    obtain ⟨rid, b, y, a₁, a₂, a₃⟩ := run j m k out' hm z
    refine ⟨m, out', rid, b, y, hm, z, a₁, a₂, a₃, fun m' out'' u v => ?_, fun o a x h => ?_⟩
    · obtain ⟨rid', b', w, b₁, b₂, b₃⟩ := run j m' k out'' u v
      obtain rfl := Option.some.inj (a₁.symm.trans b₁)
      exact S.once j m' m rid (.inr (.inr ⟨_, _, _, v, b₂, b₃⟩)) (.inr (.inr ⟨_, _, _, z, a₂, a₃⟩))
    · obtain ⟨rid', b', w, got, b₁, b₂, -, res'⟩ := S.passed j m out' z
      obtain ⟨done, -, one⟩ := S.first rid b o _ y a₂ x a₃
      obtain rfl := one rid' b' w b₁ b₂
      cases a₂.symm.trans b₁
      simp only [First.moved, a.2, dite_true, Fin.eta]
      unfold Order.sumOfCells Order.reply
      rw [res' 0, (run_terms vs G S a₂ x done.stage h _ 0).2]
  · obtain ⟨-, -, -, -, -, -, h⟩ := n.batch d k e
    exact h

/-! ## Tag keys -/
theorem fold_put {G : Setting} (k : G.S) (v : G.Las k → (G.kind k).P) (y : G.Las k → G.H → (G.kind k).P)
    (ok : ∀ i, v i ∈ (G.kind k).W ∧ (G.kind k).pts.Shares ((G.kind k).slot (G.lasSlot k i)) Set.univ G.f (y i) (v i)) (l : List (G.Las k)) (hl : l.Nodup)
    (t : G.Store) (ht : ∀ i ∈ l, t k i = none) :
    l.foldl (fun t i => t.put k i (v i) (y i)) t = update t k fun i => if i ∈ l then some (v i, y i) else t k i := by
  induction l generalizing t with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, Store.put, if_pos ⟨ht i List.mem_cons_self, ok i⟩, ih (List.nodup_cons.1 hl).2]
    · rw [update_idem]
      refine congrArg _ (funext fun j => ?_)
      rw [update_self]
      by_cases a : j ∈ l
      · simp [a]
      · by_cases b : j = i
        · subst b; simp [a]
        · simp [a, b]
    · intro j hj
      have ne : j ≠ i := by rintro rfl; exact (List.nodup_cons.1 hl).1 hj
      simpa [ne] using ht j (List.mem_cons_of_mem _ hj)
theorem tagged_store {s₁ z} (e : f.store = storeOf s₁ z) (h₁ : ∀ i, f.store .low i = none) (h₂ : ∀ i, f.store .high i = none) (low high) (d : First.Dealt F) :
    tagged low high d f = { f with store := storeOf s₁ ⟨z.short, some ⟨low, high, d.low, d.high⟩⟩ } := by
  have sh {k : Kind p.Party F.Position} (a v y) : k.pts.Shares (k.slot a) Set.univ p.f (k.pts.fill (k.slot a) C'.1 v y) v := by
    have := (fills _ _ k.pts _ (k.isSlot a) C'.1 v y).1
    rwa [C'.2] at this
  unfold Core.tagged
  dsimp only
  rw [fold_put (G := F.setting C C') .low low _ (fun i => ⟨trivial, sh (k := F.kind .low) default ..⟩) _ (nodup_toList _) _ fun i _ => h₁ i,
    fold_put (G := F.setting C C') .high high _ (fun i => ⟨trivial, sh (k := F.kind .high) i.1 ..⟩) _ (nodup_toList _) (update f.store .low _)
      fun i _ => (congrFun (update_of_ne (by nofun) ..) i).trans (h₂ i)]
  congr 1
  funext k i
  cases k <;> first | exact i.elim | simp [storeOf, e]
/-- Before the first salt the store may change. -/
theorem sound_store {s₁} (S : Sound X s₁ f T) (h : f.count = 0) (t) : Sound X s₁ { f with store := t } T :=
  { S with salt := fun j e => (S.counted j e h).elim, las := fun rid B e => ((S.las rid B e).2.1 h).elim }

/-- The relation, with the tag keys. -/
def Wide (N : Counts) (X : F.Rules C C') (key : Key) (l : Left F C C' × Tab (ZV F C C')) (r : Core.Right F C C' × Tab (ZV F C C')) : Prop :=
  Rel N X key l (r.1.1, r.2) ∧ Keyed l.1.2 r.1.2
theorem wide_tags (R : Rel N X key ((s, f), T) ((c, W, V, y'), T')) (hK : Keyed f K) (k d) :
    Wide N X key ((s, if MayTag s.toFront f then tagged (fun i => F.keyLow (k i.1) i.2) (fun i => F.keyTop (k i.2.1) i.2.2) d f else f), T)
      (if MayTag c.toFront c.func then (({ c with func := tagged 0 0 d c.func }, W, V, y'), k) else ((c, W, V, y'), K), T') := by
  have hc : c.toFront = s.toFront := R.front
  by_cases key' : s.desk.book.key = none
  · rw [if_neg fun h => h.1 key', if_neg fun h => h.1 (hc ▸ key')]; exact ⟨R, hK⟩
  obtain ⟨-, i₀, some'⟩ := R.names.key.2.1 key'
  obtain ⟨z, a, b⟩ := R.twin.store.resolve_left fun e => by simp [show f.store = _ from e.1] at some'
  have a : f.store = storeOf key.2.1 z := a
  have b : c.func.store = storeOf 0 z.blank := b
  have iff : MayTag c.toFront c.func ↔ MayTag s.toFront f := by
    unfold MayTag
    rw [hc, a, b]
    simp only [storeOf, Stored.blank, Option.map_eq_none_iff]
  by_cases h : MayTag s.toFront f
  · have h' := iff.2 h
    have cnt : f.count = 0 := R.names.salts.symm.trans h.2.1
    rw [if_pos h, if_pos h', tagged_store a h.2.2.1 h.2.2.2, tagged_store b h'.2.2.1 h'.2.2.2]
    refine ⟨{ R with
      sound := sound_store R.sound cnt _, copy := sound_store R.copy (R.twin.count.symm.trans cnt) _
      twin := { R.twin with store := .inr ⟨_, rfl, rfl⟩ }
      names := { R.names with key := ⟨fun e => (key' e).elim, fun e => ⟨(R.names.key.2.1 e).1, i₀, by rw [a] at some'; exact some'⟩, R.names.key.2.2⟩ }
      desks := { R.desks with }, secrets := { R.secrets with } }, fun i v e => ?_, fun i v e => ?_⟩
    all_goals cases e; rfl
  · rw [if_neg h, if_neg (mt iff.1 h)]; exact ⟨R, hK⟩

/-! ## A step of the book -/
theorem wide_book (R : Rel N X key ((s, f), T) ((c, W, V, y'), T)) (hK : Keyed f K) (x) :
    Coupled (fun a b => a.1.1 = b.1.1 ∧ Wide N X key (a.1.2, a.2) (b.1.2, b.2)) 1 0 (law (extraL N key (.book x) (s, f)) T)
      (law (extraR N key (.book x) ((c, W, V, y'), K)) T) := by
  obtain ⟨c, g₀, name⟩ := c
  obtain rfl : c = s.toFront := R.front
  have hd : Desks s f name W := R.desks
  by_cases h : Late x
  · have bk (D : Desk F.rings) : booked (C := C) (C' := C') N x D = (fun u => let e := effect C D.book u x
        (e, { D with book := e.2, tested := (D.note (fun _ => default) (unmarked _) e.2 x e.1).1.tested })) <$> (hashes x D.book).via hashed := by
      rw [booked, if_pos h]
      erw [via_step C N hashed _ (fun _ => rfl) (fun _ => rfl) h]
      rw [Functor.map_map]
    simp only [extraL, extraR, bk, Functor.map_map, bind_map_left]
    rw [hd.book, hashes_graft, ← bind_pure_comp]
    refine coupled_same _ fun u hu g => ?_
    rw [law_bind, again _ (hashes_noDraw x _) u hu u.2 (.refl _), PMF.pure_bind, effect_graft]
    refine Coupled.pure ⟨rfl, ?_, hK⟩
    set e := effect C s.desk.book u.1 x
    have k : Keeps s.desk.book e.2 := keeps_effect C s.desk.book u.1 x
    have t := (note_pair s.desk W (fun _ => default) (fun _ => default) (unmarked _) (B := e.2) (B' := W.book) x e.1 hd.marks hd.tested).2.2
    exact { R.grow g with
      front := rfl
      pub := fun k' z => R.pub k' (k.key ▸ z)
      names := names_keep R.names k
      desks := desks_keep hd k rfl rfl rfl hd.marks t
      secrets := secrets_keep R.secrets hd k rfl rfl }
  · simp only [extraL, extraR, booked, if_neg h, map_pure, pure_bind]
    exact Coupled.pure ⟨rfl, R, hK⟩
end MoulinCores.Run.CoreSide

namespace MoulinCores.Run
open Common CoreSide

/-- **The two sides agree on all calls.** -/
theorem coreSim [Draws] (a : SimFirst) (h : SimHash) (b : SimSmall) (c : SimStart) (d : SimEnter) (e : SimEngine) (f : SimCollect) (g : SimLate)
    (vs : ValuesShown) (vo : ValuesOut) (vl : ValuesLoose) : CoreSim := by
  intro p F C C' X N key G
  refine Sim.under (Rel := Wide N X key) (fun x l r R => ?_) ⟨a p F C C' X N key, nofun, nofun⟩
  obtain ⟨⟨s, u⟩, T⟩ := l
  obtain ⟨⟨⟨cp, W, V, y⟩, K⟩, T'⟩ := r
  obtain ⟨R, hK⟩ := R
  obtain rfl : T = T' := R.tables
  have keep {u'} (k : Step u u') : Keyed u' K := by unfold Keyed; rw [k.1, k.2]; exact hK
  have lift (x) (cp' : Coupled (fun a b => a.1 = b.1 ∧ Over.Rel N X key a.2 b.2) 1 0 (Over.hostLL N X key x ((s, u), T))
      (Over.hostRL N X key x ((cp, W, V, y), T))) (st : ∀ r ∈ (Over.hostLL N X key x ((s, u), T)).support, Step u r.2.1.2) :
      Coupled (fun a b => a.1 = b.1 ∧ Wide N X key a.2 b.2) 1 0 (Core.coreLL N X key (.inl x) ((s, u), T))
        (Core.coreRL N X key (.inl x) (((cp, W, V, y), K), T)) := by
    rw [show Core.coreLL N X key (.inl x) ((s, u), T) = (Over.hostLL N X key x ((s, u), T)).map id from (PMF.map_id _).symm]
    exact Coupled.map ((coupled_with cp' st).mono (fun a b r => ⟨r.1.1, r.1.2, keep r.2⟩) le_rfl le_rfl)
  have turn (x) (ag : Over.Agree N X key x) := lift (.inl (.inr x)) (ag _ _ R) fun r hr => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact step_late x s u T z hz
  rcases x with ((z | x) | z) | x
  · refine lift _ (h p F C C' X N key z _ _ R) fun r hr => ?_
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_leaves (P := fun r => Step u r.2.2) (leaves_map (leaves_all _ fun _ => .refl u)) T z hz
  · refine turn x ?_
    rcases x with z | ⟨x, y⟩ | j | ⟨j, o | o⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
    · exact b p F C C' X N key _ G trivial
    · exact b p F C C' X N key _ G trivial
    · exact b p F C C' X N key _ G trivial
    · exact c p F C C' X N key _ G trivial
    · exact b p F C C' X N key _ G trivial
    · exact f p F C C' X N key _ G trivial
    · exact b p F C C' X N key _ G trivial
    · exact g p F C C' X N key _ G trivial
    · by_cases hz : ∃ j m x y, z = .enter j m x y
      · obtain ⟨j, m, x, y, rfl⟩ := hz; exact d p F C C' X N key _ G trivial
      · refine e p F C C' X N key _ G ?_
        cases z <;> first | trivial | exact hz ⟨_, _, _, _, rfl⟩
  · have e₁ : Over.hostLL N X key (.inr z) ((s, u), T) = .pure ((s.desk.book.key, s.desk.book.signed), (s, u), T) := PMF.pure_map ..
    have e₂ : Over.hostRL N X key (.inr z) ((cp, W, V, y), T) = .pure ((W.book.key, W.book.signed), (cp, W, V, y), T) := PMF.pure_map ..
    refine lift _ (by rw [e₁, e₂]; exact Coupled.pure ⟨by rw [show W.book = _ from R.desks.book]; rfl, R⟩) fun r hr => ?_
    rw [e₁] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .refl u
  · refine Coupled.map (?_ : Coupled (fun a b => a.1.1 = b.1.1 ∧ Wide N X key (a.1.2, a.2) (b.1.2, b.2)) 1 0
      (Over.law (Core.extraL N key x (s, u)) T) (Over.law (Core.extraR N key x ((cp, W, V, y), K)) T))
    cases x with
    | front => exact Coupled.pure ⟨R.front.symm, R, hK⟩
    | tags k dl => exact Coupled.pure ⟨rfl, wide_tags R hK k dl⟩
    | book x => exact wide_book R hK x
    | signer j a ν κ => exact Coupled.pure ⟨signer_eq vs vo vl G R hK a ν κ, R, hK⟩
    | helper j m =>
      refine Coupled.pure ⟨?_, R, hK⟩
      have t : Over.StandRel (u.stand j m) (cp.func.stand j m) := R.twin.stand j m
      dsimp only
      rcases z : u.stand j m with _ | _ | _ | _ | out <;> rcases z' : cp.func.stand j m with _ | _ | _ | _ | out' <;> rw [z, z'] at t <;>
        first | rfl | exact t.elim | exact congrArg some (helper_eq vo vl G R z z') | cases t
    | fine => exact Coupled.pure ⟨propext ⟨fun _ => fine vs vl G R, fun _ => trivial⟩, R, hK⟩

end MoulinCores.Run
