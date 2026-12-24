import Refine.Aggregate.Proof.Follow
open Aggregate.Iop.KeyLists aggregate_verify

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Common
open Aggregate.Iop
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (Addr SName Salt Lst)

theorem kept_err {α ε β : Type} (e : ε) (f : α → OptionT Result β) :
    (kept (.ok (.Err e : core.result.Result α ε)) >>= f : OptionT Result β) = .ok none := by
  simp only [kept, bind_ok]
  show OptionT.bind _ _ = _
  unfold OptionT.bind OptionT.mk
  simp only [bind_tc_ok]
  rfl
theorem kept_ok {α ε β : Type} (x : α) (f : α → OptionT Result β) :
    (kept (.ok (.Ok x : core.result.Result α ε)) >>= f : OptionT Result β) = f x := by
  simp only [kept, bind_ok]
  show OptionT.bind _ _ = _
  unfold OptionT.bind OptionT.mk
  simp only [bind_tc_ok]

theorem valOf_run [X : aggregate_verify.Ext] {G : In → Val} {c : header.Header} {com}
    (h : HeaderIs (G ⟨none, ·⟩) c com) (s : systems.Systems) (q : Query) :
    run s (valOf c.id) q = run s (G (none, .keys com)) q := by
  unfold run
  rw [arr_congr (u := valOf c.id) (v := G (none, .keys com)) fun w hw => ?_]
  have := congrFun h.2.2.2.2.2.2 ⟨w.val, hw⟩
  simp only [fn, cv] at this
  rw [show (Fin.castLE (by norm_num) ⟨w.val, hw⟩ : Fin 110) = w from Fin.ext rfl] at this
  rw [← this]
  simp only [valOf, wds, List.getD_eq_getElem?_getD, List.getElem?_map]
  have hl : w.val < c.id.val.length := by simp; omega
  simp [List.getElem?_eq_getElem hl]

theorem whole_eq (registered : Registered) (loads : Loads) (refined : Refined) {files F} (ht : Tables files F)
    (hc : Commits F) {h : Sha} {G : In → Val} (hG : Frames h G) (y : Ending) : ∃ ready : Compile.Cls → Prop,
    whole ⟨h, files⟩ y = .ok (if Takes h (keysOf y.list) ∧ Allowed ready y.query ∧
      Accepts F G ⟨Mod.Scheme.build F (keysOf y.list) (Built.mats (Registry.table (onBytes h)) (keysOf y.list))
        (saltOf h (keysOf y.list) y.salt), (read y.query).com, (read y.query).call, (read y.query).bytes⟩
      then some (results (read y.query)) else none) := by
  obtain ⟨file, hs⟩ := ht
  let X : aggregate_verify.Ext := ⟨h, files⟩
  obtain ⟨r, er, hr, -⟩ := WP.spec_imp_exists (registered F G hc hG Unit idle y.list y.salt ())
  unfold whole
  rw [er]
  cases r with
  | Err e =>
    refine ⟨fun _ => False, ?_⟩
    rw [kept_err, if_neg fun c => hr c.1]
  | Ok x =>
    obtain ⟨ht, hcom, -, -⟩ := hr
    obtain ⟨s, es, ready, fit, -⟩ := WP.spec_imp_exists ((loads F file (hs h)).2 _ _ _ hcom)
    refine ⟨ready, ?_⟩
    have ht' : Takes h (keysOf y.list) := ht
    rw [kept_ok, es, bind_ok, valOf_run hcom, refined F ready G s fit hG]
    simp only [ht', true_and]
    rfl

theorem serve_ask {Q Q' σ α : Type} {A : Q → Type} {R : Q' → Type} (h : (x : Q) → σ → Prog Q' R (A x × σ)) (x : Q)
    (n : A x → Prog Q A α) (s : σ) : (Prog.ask x n).serve h s = h x s >>= fun r => (n r.1).serve h r.2 := rfl

theorem below_unif {α : Type} {i j : Fintype α} {k l : Nonempty α} {f g : α → _root_.Aggregate.Closed Prop}
    (h : ∀ a, (f a).Below (g a)) : (sample (@unif α i k) >>= f).Below (sample (@unif α j l) >>= g) :=
  unif_congr i j k l ▸ Prog.Below.right _ h

variable {F : Mod.Scheme.Fixed Nw} {b : Fips204.Bound} {U : ℕ}

def listFor (y : Ending) : Lst := if (keysOf y.list).length ≤ 16128 then keysOf y.list else []
def saltIn (y : Ending) : Slice U8 := slice (saltFrame ((listFor y).flatMap (tr ·.1)))
def submitted (w : Ending × Block) : Built.Sub × Unit :=
  (⟨listFor w.1, saltOf (fun _ => w.2) (listFor w.1) w.1.salt, (read w.1.query).com, (read w.1.query).call,
    (read w.1.query).bytes⟩, ())
/-- The adversary, and then one call for the salt of its list. -/
def closing (A : Forger F b U) (pk : Fin U → Common.Bytes) :
    Prog (Asked F b U ⊕ Slice U8) (Two Call.Answer fun _ => Block) (Ending × Block) :=
  A pk >>= fun y => .ask (.inr (saltIn y)) fun d => pure (y, d)

def wins (files : Usize → Slice U8 × Slice U8 × Slice U8)
    (bad : (Fin U → Common.Bytes) → Seeing F b U → Lst → List Shown → Prop) (h : Sha) (pk : Fin U → Common.Bytes)
    (y : Ending) (v : Seeing F b U) : Prop :=
  ∀ r, whole ⟨h, files⟩ y = .ok r → ∃ shown ∈ r, bad pk v (keysOf y.list) shown ∧
    (y.salt matches .Drawn _ → (.inl (keysOf y.list), saltOf h (keysOf y.list) y.salt) ∈ v.lists)
def Carries (bad : (Fin U → Common.Bytes) → Seeing F b U → Lst → List Shown → Prop)
    (Φ : (Fin U → Common.Bytes) → Built.Sub → Prop → Seeing F b U → Prop) : Prop :=
  ∀ pk v v' (o : Built.Sub) (ok : Prop), ok → ¬ Mod.Scheme.Refuses o.list → v.signed = v'.signed → v.corrupt = v'.corrupt →
    bad pk v o.list (results ⟨o.shown, o.call, o.bytes⟩) → Φ pk o ok v'
def gained (Φ : (Fin U → Common.Bytes) → Built.Sub → Prop → Seeing F b U → Prop) (G : In → Val) (pk : Fin U → Common.Bytes)
    (T : Addr → Digest.Stream) (s₀ : KeyLists.Salt) (w : Ending × Block) (v : Seeing F b U) : Prop :=
  (Built.form F b Built.onRequest).admitted T v.lists (submitted w).1 ∧
    Leaves id (((Built.form F b Built.onRequest).proof.verify ((Built.form F b Built.onRequest).stmt T s₀ (submitted w).1)
      (submitted w).2).via fun c => (pure (G c) : _root_.Aggregate.Closed _)) ∧
    ∀ ok : Prop, ok → Φ pk (submitted w).1 (ok ∧ (Built.form F b Built.onRequest).admitted T v.lists (submitted w).1) v

theorem saltOf_at (h : Sha) (l : Lst) (s : key_list.Salt) :
    saltOf (fun _ => h (slice (saltFrame (l.flatMap (tr ·.1))))) l s = saltOf h l s := by
  cases s <;> rfl

theorem listed {G T S r seen} {v v' : Seeing F b U} (y : Ending) (h : Follows G T S r seen v v')
    (hs : (seen (saltIn y)).isSome) (hl : (keysOf y.list).length ≤ 16128)
    (hd : y.salt matches .Drawn _ → (.inl (keysOf y.list), saltOf (patch G (seeded T S r)) (keysOf y.list) y.salt) ∈ v.lists) :
    Built.onRequest.registered v'.lists (keysOf y.list) (saltOf (patch G (seeded T S r)) (keysOf y.list) y.salt) := by
  have el : listFor y = keysOf y.list := if_pos hl
  unfold saltIn at hs
  rw [el, ← sName_val _ (by omega)] at hs
  obtain ⟨l, s, q⟩ := y
  cases s with
  | Drawn σ => exact .inl (h.drawn _ _ (hd rfl))
  | Hashed => exact .inr (salt_seeded G T S r (keysOf l) (hl.trans (by norm_num)) ▸ h.named _ hs)

theorem wins_gained (registered : Registered) (loads : Loads) (refined : Refined) {files} (ht : Tables files F)
    (hc : Commits F) {bad Φ} (hΦ : Carries (F := F) (b := b) (U := U) bad Φ) {G T S r seen} {v v' : Seeing F b U} (pk s₀) (y : Ending)
    (h : Follows G T S r seen v v') (hs : (seen (saltIn y)).isSome) (hw : wins files bad (patch G (seeded T S r)) pk y v) :
    gained Φ G pk T s₀ (y, patch G (seeded T S r) (saltIn y)) v' := by
  obtain ⟨ready, e⟩ := whole_eq registered loads refined ht hc (apart.2.2 G (seeded T S r)) y
  obtain ⟨shown, hs', hb, hd⟩ := hw _ e
  split_ifs at hs' with c
  · obtain rfl : results (read y.query) = shown := Option.some.inj hs'
    obtain ⟨tk, -, acc⟩ := c
    have hl : (keysOf y.list).length ≤ 16128 := by
      by_contra hc
      exact tk.1 (Or.inr (by omega))
    have el : listFor y = keysOf y.list := if_pos hl
    have es : saltOf (fun _ => patch G (seeded T S r) (saltIn y)) (keysOf y.list) y.salt =
        saltOf (patch G (seeded T S r)) (keysOf y.list) y.salt := by
      unfold saltIn
      rw [el, saltOf_at]
    have tk' : Built.Taken T (keysOf y.list) := by
      have e : Built.Taken (Registry.table (onBytes (patch G (seeded T S r)))) (keysOf y.list) :=
        ⟨tk.1, fun pk hp => ⟨(tk.2 pk hp).1, _, (tk.2 pk hp).2⟩⟩
      exact table_seeded G T S r ▸ e
    have reg := listed y h hs hl hd
    rw [table_seeded] at acc
    obtain ⟨o, eo⟩ : ∃ o : Built.Sub, o = ⟨keysOf y.list, saltOf (patch G (seeded T S r)) (keysOf y.list) y.salt,
      (read y.query).com, (read y.query).call, (read y.query).bytes⟩ := ⟨_, rfl⟩
    have es' : (submitted (y, patch G (seeded T S r) (saltIn y))).1 = o := by simp only [submitted, el, es, eo]
    have adm : (Built.form F b Built.onRequest).admitted T v'.lists o := eo ▸ ⟨reg, tk'⟩
    have st : (Built.form F b Built.onRequest).stmt T s₀ o = o.claim F T := if_pos trivial
    unfold gained
    rw [es', st]
    subst eo
    exact ⟨adm, acc, fun ok hok => hΦ pk v v' _ _ ⟨hok, adm⟩ tk.1 h.signed h.corrupt hb⟩
  · cases hs'

variable [Fintype (Slice U8)] [Fintype Block]

theorem reader_eq (A : Forger F b U) : (reader A).whole = fun pk T _ => submitted <$>
    (Prod.fst <$> (closing A pk).serve relay fun _ => none).via (Lazy.fromTable (F := Built.form F b Built.onRequest) T) := by
  funext pk T s
  refine (congrArg (Prog.via _) ?_).trans (via_map _ _ _)
  simp only [reader, closing, serve_seq]
  refine Eq.trans ?_ ((Functor.map_map _ _ _).trans (_root_.map_bind _ _ _)).symm
  refine congrArg (Prog.bind _) (funext fun w => ?_)
  exact (LawfulMonad.bind_assoc (answer (saltIn w.1) w.2) (fun r => pure ((w.1, r.1), r.2))
    fun a => pure (submitted a.1)).symm

theorem salted_seeded (G : In → Val) (T : Addr → Digest.Stream) (S : SName → KeyLists.Salt) (r : Sha) :
    salted (patch G (seeded T S r)) = saltFrom (F := F) (b := b) S := by
  funext l
  rcases l with l | z
  · rfl
  · exact congrArg pure (hashed_seeded G T S r z)

omit [Fintype (Slice U8)] [Fintype Block] in
theorem follows_start (G : In → Val) (T : Addr → Digest.Stream) (S : SName → KeyLists.Salt) (r : Sha) :
    Follows (F := F) (b := b) (U := U) G T S r (fun _ => none) ⟨[], [], []⟩ ⟨[], [], []⟩ :=
  ⟨rfl, rfl, fun _ _ => id, fun _ _ m => absurd m List.not_mem_nil, fun _ _ m => absurd m List.not_mem_nil,
    fun _ _ m => absurd m.symm (Option.some_ne_none _), fun _ m => absurd m Bool.false_ne_true⟩

theorem last_below (registered : Registered) (loads : Loads) (refined : Refined) {files} (ht : Tables files F)
    (hc : Commits F) {bad Φ} (hΦ : Carries (F := F) (b := b) (U := U) bad Φ) (sk : Fin U → (mldsa65 Fips204.real b).SK)
    (sign : Fin U → Common.Bytes → _root_.Aggregate.Closed (Option (mldsa65 Fips204.real b).Sig))
    (G : In → Val) (T : Addr → Digest.Stream) (S : SName → KeyLists.Salt) (r : Sha) (pk : Fin U → Common.Bytes)
    (s₀ : KeyLists.Salt) (y : Ending) (seen : Seen) (v v' : Seeing F b U) (h : Follows G T S r seen v v') :
    (pure (wins files bad (patch G (seeded T S r)) pk y v) : _root_.Aggregate.Closed Prop).Below
      (((Prog.ask (.inr (saltIn y)) fun d => pure (y, d)).serve (stepping (relayWith fun x => fresh x (r x)) relayNext) seen).serve
        (act sk sign G T (saltFrom S)) v' >>= fun w => pure (gained Φ G pk T s₀ w.1.1 w.2)) := by
  obtain ⟨seen', v'', e, h', hs⟩ := answer_act sk sign G T S r h (saltIn y)
  have e' : ((Prog.ask (.inr (saltIn y)) fun d => pure (y, d)).serve (stepping (relayWith fun x => fresh x (r x)) relayNext)
      seen).serve (act sk sign G T (saltFrom S)) v' = pure (((y, patch G (seeded T S r) (saltIn y)), seen'), v'') := by
    refine (congrArg (Prog.serve _ · v') (serve_ask _ _ _ _)).trans ?_
    rw [serve_seq, e, pure_bind]
    rfl
  rw [e', pure_bind]
  exact Prog.Below.pure (wins_gained registered loads refined ht hc hΦ pk s₀ y h' hs)

theorem run_below (registered : Registered) (loads : Loads) (refined : Refined) {files} (ht : Tables files F)
    (hc : Commits F) {bad Φ} (hΦ : Carries (F := F) (b := b) (U := U) bad Φ) (A : Forger F b U)
    (sk : Fin U → (mldsa65 Fips204.real b).SK)
    (sign : Fin U → Common.Bytes → _root_.Aggregate.Closed (Option (mldsa65 Fips204.real b).Sig))
    (G : In → Val) (T : Addr → Digest.Stream) (pk : Fin U → Common.Bytes) (s₀ : KeyLists.Salt) :
    (do let S ← sample (unif (SName → KeyLists.Salt)); let r ← sample (unif Sha)
        let w ← ((A pk).via (withHash (patch G (seeded T S r)))).serve (host sk sign (salted (patch G (seeded T S r)))) ⟨[], [], []⟩
        pure (wins files bad (patch G (seeded T S r)) pk w.1 w.2) : _root_.Aggregate.Closed Prop).Below
    ((((Prod.fst <$> (closing A pk).serve relay fun _ => none).via (Lazy.fromTable (F := Built.form F b Built.onRequest) T)).via
      (withHash G)).serve (host sk sign fun _ => sample (unif KeyLists.Salt)) ⟨[], [], []⟩ >>= fun w =>
        pure (gained Φ G pk T s₀ w.1 w.2)) := by
  rw [serve_act, serve_map, bind_map_left]
  refine Prog.Below.trans ?_ (.of_same (((relay_ahead (closing A pk) fun _ => none).serve _ _).left _).symm)
  rw [serve_seq, Common.serve_sample, bind_map_left, LawfulMonad.bind_assoc]
  refine (Prog.Below.of_same (Prog.Same.sample_swap _ _ _)).trans (Prog.Below.right _ fun r => ?_)
  refine Prog.Below.trans ?_ (.of_same ((act_ahead sk sign G T _ _).left _).symm)
  rw [LawfulMonad.bind_assoc]
  refine Prog.Below.right _ fun S => ?_
  rw [salted_seeded, closing, serve_seq, serve_seq, LawfulMonad.bind_assoc]
  exact follows sk sign G T S r (A pk) (fun y v => pure (wins files bad (patch G (seeded T S r)) pk y v)) _
    (last_below registered loads refined ht hc hΦ sk sign G T S r pk s₀) (follows_start G T S r)

theorem whole_below (loads : Loads) (refined : Refined) (registered : Registered) {files} (ht : Tables files F)
    (hc : Commits F) {bad Φ} (hΦ : Carries (F := F) (b := b) (U := U) bad Φ) (A : Forger F b U) :
    wholeGame files A bad ≤ chance (ending (F := Built.form F b Built.onRequest) Φ (reader A).whole.machine) := by
  rw [reader_eq]
  refine le_trans ?_ (@played_below _ _ _ _ (Built.form F b Built.onRequest) U (inferInstance : Fintype In) _ submitted
    (fun pk T _ => (Prod.fst <$> (closing A pk).serve relay fun _ => none).via (Lazy.fromTable T)) (gained Φ) Φ
    fun _ _ _ _ _ _ hw => hw)
  refine Prog.Below.pr ((Prog.Below.of_same (patch_seeded_unif _).symm).trans ?_) _
  refine below_unif fun G => ?_
  refine (Prog.Below.of_same ((Prog.Same.right _ fun T => (Prog.Same.right _ fun S => Prog.Same.sample_comm _ _ _).trans
    (Prog.Same.sample_comm _ _ _)).trans (Prog.Same.sample_comm _ _ _))).trans (Prog.Below.right _ fun keys => ?_)
  refine below_unif fun T => ?_
  refine (Prog.Below.of_same (Prog.Same.sample_const _ _).symm).trans (Prog.Below.right _ fun s₀ => ?_)
  exact run_below registered loads refined ht hc hΦ A _ _ G T (pub keys) s₀

theorem forged_le (loads : Loads) (refined : Refined) (registered : Registered) {files} (ht : Tables files F)
    (hc : Commits F) (A : Forger F b U) : wholeGame files A forged ≤ advantage (reader A).whole.machine :=
  (whole_below loads refined registered ht hc (Φ := forging (F := Built.form F b Built.onRequest))
    (fun _ _ _ o _ hok _ hs hr ⟨u, _, hp, h1, h2, h3⟩ =>
      ⟨u, _, hok, List.mem_map_of_mem (pairs_results_sub o ▸ hp), h1, hr ▸ h2, hs ▸ h3⟩) A).trans_eq (ending_forging _)

theorem misweighed_le (loads : Loads) (refined : Refined) (registered : Registered) {files} (ht : Tables files F)
    (hc : Commits F) (A : Forger F b U) : wholeGame files A misweighed ≤ unextracted (reader A).whole.machine :=
  (whole_below loads refined registered ht hc (Φ := misweighs)
    (fun _ _ _ _ _ hok hl _ _ ⟨r, hr, h⟩ => ⟨hok, hl, r, hr, h⟩) A).trans (misweighs_le _)

end Refine.Aggregate
