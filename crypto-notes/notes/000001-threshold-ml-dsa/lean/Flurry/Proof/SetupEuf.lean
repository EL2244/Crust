import Flurry.Proof.SetupMoves
/-! # A win with a forged signature breaks an honest identity key -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
open scoped ENNReal
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} {α β τ : Type}

/-! ## What holds in every run -/
structure Inv (S : Strings G K) (g : Ora G) (Lg : List (Party G × Bytes) → τ → Prop) (vk : Party G → I.PK) (s : St G I K τ) :
    Prop where
  keys : ∀ i ∉ G.C, s.1.vk i = vk i
  ver : ∀ x ∈ s.1.passed, x.1 ∉ G.C → Ver g (vk x.1) x
  vouch : ∀ n ∈ s.1.h, ∀ j r, (j, S.vouch n r) ∈ s.1.signed → ∃ r', S.vouch n r = S.vouch n r' ∧ (j, r') ∈ s.2.1.1.vouched
  long : Long s.2.1.1
  pair : ∀ n ∈ s.1.h, ∀ i y, (i, S.pair n y) ∈ s.1.signed → (s.1.sent y.1 y.2.1).map (·.1) = some y.2.2
  log : Lg s.1.signed s.2.2
variable {S : Strings G K} {g : Ora G} {Lg : List (Party G × Bytes) → τ → Prop} {vk : Party G → I.PK} {s s' : St G I K τ}
  {a : Rho × Mat} {E : Steps G I K τ}
theorem Inv.mild (ap : S.Apart) (h : Inv S g Lg vk s) (m : Mild S g Lg s.1 s.2.1.1 s') : Inv S g Lg vk s' := by
  refine ⟨m.vk ▸ h.keys, fun x hx c => (m.passed.2 x hx).elim (h.ver x · c) fun u => h.keys _ c ▸ u, fun n hn j r u => ?_,
    m.long h.long, fun n hn i y u => ?_, m.log⟩ <;> rw [m.h] at hn
  · rcases m.signed.2 _ u with u | u
    · exact (h.vouch n hn j r u).imp fun _ v => ⟨v.1, m.vouched v.2⟩
    · exact (u n hn).resolve_left fun v => v (.inl ⟨r, rfl⟩)
  · rcases m.signed.2 _ u with u | u
    · exact m.sent ▸ h.pair n hn i y u
    · obtain ⟨r', e, -⟩ := (u n hn).resolve_left fun v => v (.inr ⟨y, rfl⟩)
      exact absurd e.symm ((ap n).2.2 _ _)
theorem Inv.listed (ap : S.Apart) (h : Inv S g Lg vk s) (m : Listed S Lg s.1 s.2.1.1 s') : Inv S g Lg vk s' := by
  obtain ⟨n, hn, u⟩ := m.signed
  refine ⟨fun i c => (m.vk i c).trans (h.keys i c), m.passed ▸ h.ver, fun n' e j r v => ?_, m.long h.long,
    fun n' e i y v => ?_, m.log⟩ <;> cases hn.symm.trans e
  · obtain ⟨y, e, -⟩ := (u _ v).resolve_left fun v => v (.inl ⟨r, rfl⟩)
    exact absurd e ((ap n).2.2 _ _)
  · obtain ⟨y', e, v⟩ := (u _ v).resolve_left fun v => v (.inr ⟨y, rfl⟩)
    exact (ap n).2.1 e ▸ v
theorem Inv.step (ap : S.Apart) (hE : Logs E Lg) (strict ek own) (x : Move G I K) (h : Inv S g Lg vk s) :
    ∀ r ∈ (moveK S strict ek own (lowK g a E) x s).support, Inv S g Lg vk r.2 := fun r hr =>
  (reach_host hE strict ek own x s h.log s rfl r (moveK_eq S strict ek own _ x s ▸ hr)).elim (h.mild ap) (h.listed ap)
theorem Inv.first {t : τ} (h : Lg [] t) : Inv S g Lg vk (.first vk, first, t) :=
  ⟨fun _ _ => rfl, nofun, nofun, ⟨nofun, nofun⟩, nofun, h⟩
theorem run_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : Kernel R' τ) (f : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) (s : σ) (t : τ) :
    Flurry.run h (p.serve f s) t = (Flurry.run (served h f) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ext_mean fun F => (worth_serve h f (fun a t => F (a, t)) p s t).trans (mean_map _ _ F).symm
theorem run_keeps {Q σ : Type} {R : Q → Type} {h : Kernel R σ} (J : σ → Prop)
    (keep : ∀ x s, J s → ∀ r ∈ (h x s).support, J r.2) (p : Prog Q R α) :
    ∀ s, J s → ∀ r ∈ (Flurry.run h p s).support, J r.2 := by
  induction p with
  | ret a => intro s i r hr; rw [run_ret, PMF.mem_support_pure_iff] at hr; exact hr ▸ i
  | draw q k ih => intro s i r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s i r hr
  | ask x k ih => intro s i r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ _ (keep x s i b hb) r hr
/-- A certificate that passed has T signatures among those noted. -/
def Noted (S : Strings G K) (y : Result G I K w) : Prop := y.2.1 → ∃ n ∈ y.2.2.h, ∃ (V : Finset (Party G))
  (sg : Party G → I.Sig), G.T ≤ #V ∧ ∀ j ∈ V, (j, S.vouch n y.1.r, sg j) ∈ y.2.2.passed
theorem front_inv (ap : S.Apart) (hE : Logs E Lg) {t : τ} (h : Lg [] t) (strict ek own) (𝒜 : Adversary G I K w) :
    ∀ r ∈ (Flurry.run (lowK g a E) (front S strict ek own vk 𝒜 a) (first, t)).support,
      Inv S g Lg vk (r.1.2.2, r.2) ∧ Noted S r.1 := by
  intro r hr
  simp only [front, run_bind, run_served, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, run_pure,
    PMF.mem_support_pure_iff] at hr
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := hr
  have i := run_keeps (Inv S g Lg vk) (fun x s h => h.step ap hE strict ek own x) _ _ (Inv.first h) x hx
  have c := reach_certified (S := S) (g := g) (a := a) (E := E) x.1 x.2 i.log x.2 rfl (y.1.1, y.1.2, y.2)
    (by rw [fixed_onK, PMF.mem_support_map_iff]; exact ⟨y, hy, rfl⟩)
  refine ⟨i.mild ap c.1, fun ok => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ok
  obtain ⟨l, n, hn, u⟩ := c.2.2 v hv
  exact ⟨n, c.1.h ▸ hn, _, _, l, u⟩
theorem logs_still (e : (x : Ext G K) → P (x.Ans I)) : Logs (still g e) fun _ _ => True :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

/-! ## The split of a win -/
/-- A signature of p passed on a string that p did not sign. -/
def Desk.Forged (d : Desk G I K) (p : Party G) : Prop := ∃ x ∈ d.passed, x.1 = p ∧ (p, x.2.1) ∉ d.signed
/-- The mean of F at the end of a run on the parties' own keys. -/
def played (S : Strings G K) (g : Ora G) (strict : Prop) (𝒜 : Adversary G I K w) (id : Party G → I.PK × I.SK)
    (kem : Party G → K.EK × K.DK) (own : Party G → PairKey) (F : Result G I K w → Prop → Mem G → Prop) : PMF Prop :=
  (ran g (still g (keyed (fun i => (id i).2) fun i => (kem i).2)) ()
    (front S strict (fun i => (kem i).1) own (fun i => (id i).1) 𝒜) F).map Prod.fst
theorem wins_le (few : #G.C < G.T) (ap : S.Apart) (𝒜 : Adversary G I K w) (id kem own) :
    mean (played S g False 𝒜 id kem own Wins) ind ≤
      mean (played S g False 𝒜 id kem own fun y ok m => y.2.2.Sound ∧ Beyond y.1 ok m) ind +
      ∑ p ∈ G.Cᶜ, mean (played S g False 𝒜 id kem own fun y _ _ => y.2.2.Forged p) ind := by
  simp only [played, mean_map, mean_ran, worth, ← mean_sum, ← mean_add]
  refine mean_mono _ fun a _ => mean_mono _ fun r hr => ?_
  obtain ⟨i, c⟩ := front_inv ap (logs_still _) trivial _ _ _ 𝒜 r hr
  refine le_trans (ind_mono fun h => ?_) ((ind_or_le _ _).trans (add_le_add le_rfl (ind_exists_mem_le _ _)))
  by_cases sd : r.1.2.2.Sound
  · obtain ⟨n, hn, V, sg, l, u⟩ := c h.1
    obtain ⟨j, hj, hc⟩ := exists_mem_notMem_of_card_lt_card (few.trans_le l)
    obtain ⟨r', e, v⟩ := i.vouch n hn j _ (sd _ (u j hj) hc)
    cases (ap n).1 (show _ = 1952 by rw [h.2.1.2.2.1]; exact encodings.2.2.1 _) (show r'.pk.length = 1952 from i.long.2 _ v) e
    exact .inl ⟨sd, ⟨j, v⟩, h.2⟩
  · simp only [Desk.Sound, not_forall] at sd
    obtain ⟨x, hx, hc, u⟩ := sd
    exact .inr ⟨x.1, mem_compl.2 hc, x, hx, rfl, u⟩

/-! ## The forger -/
abbrev SigLog (I : SigScheme Bytes fun _ => Out) := List (Bytes × Option I.Sig)
theorem serve_oracle (sk : I.SK) (x : P α) (l : SigLog I) :
    (x.via (R' := Two (fun _ => Out) fun _ => Option I.Sig) fun y => call (Sum.inl y)).serve (I.oracle sk) l = (·, l) <$> x := by
  rw [Common.serve_via]
  exact (congrArg (x.serve · l) (funext fun _ => funext fun _ => serve_call ..)).trans
    ((serve_still call x l).trans (by rw [via_self]))
/-- The lasting steps of the forger, whose party p signs by the oracle. -/
def byOracle (p : Party G) (e : (x : Ext G K) → P (x.Ans I)) :
    (x : Ext G K) → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option I.Sig) (x.Ans I)
  | .sign i m => if i = p then call (Sum.inr m) else (e (.sign i m)).via fun y => call (Sum.inl y)
  | x => (e x).via fun y => call (Sum.inl y)
def logged (g : Ora G) (p : Party G) (sk : I.SK) (e : (x : Ext G K) → P (x.Ans I)) : Steps G I K (SigLog I) :=
  fun x t => (onH g ((byOracle p e x).serve (I.oracle sk) t)).map fun r => (x.at g r.1, r.2)
theorem logged_eq (p : Party G) (sk : I.SK) (e : (x : Ext G K) → P (x.Ans I)) (x t) :
    (∃ m, x = .sign p m ∧ ∃ q : PMF (x.Ans I × Option I.Sig), HEq (q.map Prod.fst) (onH g (I.sign sk m)) ∧
      logged g p sk e x t = q.map fun s => (s.1, (m, s.2) :: t)) ∨
    ((∀ m, x ≠ .sign p m) ∧ logged g p sk e x t = (onH g (e x)).map fun r => (x.at g r, t)) := by
  have k (y : P (x.Ans I)) : (onH g ((·, t) <$> y)).map (fun r => (x.at g r.1, r.2)) = (onH g y).map fun r => (x.at g r, t) := by
    rw [onH, fx_map, PMF.map_comp]; rfl
  cases x with
  | sign i m =>
    by_cases c : i = p
    · subst c
      refine .inl ⟨m, rfl, (onH g (I.sign sk m)).map fun s => (s, s), heq_of_eq (by rw [PMF.map_comp]; exact PMF.map_id _), ?_⟩
      rw [logged, byOracle, if_pos rfl, PMF.map_comp]
      exact (PMF.map_id _).trans ((congrArg (onH g) (serve_call ..)).trans (fx_map ..))
    · exact .inr ⟨fun _ e => c (by cases e; rfl), by rw [logged, byOracle, if_neg c]; erw [serve_oracle]; exact k _⟩
  | _ => exact .inr ⟨nofun, (congrArg (fun y => (onH g y).map _) (serve_oracle ..)).trans (k _)⟩
theorem logs_logged (p : Party G) (sk : I.SK) (e : (x : Ext G K) → P (x.Ans I)) :
    Logs (logged g p sk e) fun l t => ∀ m ∈ t.map Prod.fst, (p, m) ∈ l := by
  refine ⟨fun _ _ _ l h m u => l (h m u), fun x l t h u r hr => ?_⟩
  rcases logged_eq (g := g) p sk e x t with ⟨m, rfl, q, -, e⟩ | ⟨-, e⟩ <;> rw [e, PMF.mem_support_map_iff] at hr <;>
    obtain ⟨y, -, rfl⟩ := hr
  · exact List.forall_mem_cons.2 ⟨u _ _ rfl, h⟩
  · exact h
/-- What the forger outputs. -/
def found [Inhabited I.Sig] (p : Party G) (y : Result G I K w) : Bytes × I.Sig :=
  ((y.2.2.passed.find? fun x => x.1 = p ∧ (p, x.2.1) ∉ y.2.2.signed).map (·.2)).getD default
/-- The last test of the game of forgery. -/
def judged (pk : I.PK) (r : (Bytes × I.Sig) × SigLog I) : P Prop := do pure ((← I.verify pk r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.map Prod.fst)
theorem forged_le [Inhabited I.Sig] (ap : S.Apart) (nd : ∀ k m s, NoDraw (I.verify k m s)) (𝒜 : Adversary G I K w) {p : Party G}
    (hp : p ∉ G.C) (k : I.PK × I.SK) (id kem own) :
    mean (played S g False 𝒜 (update id p k) kem own fun y _ _ => y.2.2.Forged p) ind ≤
      mean ((ran g (logged g p k.2 (keyed (fun i => (id i).2) fun i => (kem i).2)) []
        (front S False (fun i => (kem i).1) own (update (fun i => (id i).1) p k.1) 𝒜) fun y _ _ => found p y).bind
        fun r => onH g (judged k.1 r)) ind := by
  have ev : (fun i => (update id p k i).1) = update (fun i => (id i).1) p k.1 := funext fun i => apply_update (fun _ => Prod.fst) ..
  simp only [played, mean_map, mean_bind, mean_ran, ev]
  refine mean_mono _ fun a _ => ?_
  rw [worth_abs (L := lowK g a (logged g p k.2 (keyed (fun i => (id i).2) fun i => (kem i).2))) (fun s => (s.1, ())) ?_ _ _ (first, [])]
  · refine mean_mono _ fun r hr => ?_
    obtain ⟨i, -⟩ := front_inv ap (logs_logged p k.2 _) (fun _ h => absurd h List.not_mem_nil) _ _ _ 𝒜 r hr
    by_cases f : r.1.2.2.Forged p
    swap; · exact (ind_neg f).trans_le zero_le
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x => x.1 = p ∧ (p, x.2.1) ∉ r.1.2.2.signed).2
      (f.imp fun x u => ⟨u.1, by simpa using u.2⟩))
    have u : x.1 = p ∧ (p, x.2.1) ∉ r.1.2.2.signed := by simpa using List.find?_some hx
    have v := i.ver x (List.mem_of_find?_eq_some hx) (u.1 ▸ hp)
    obtain ⟨b, hb⟩ := noDraw_value (nd k.1 x.2.1 x.2.2) g.h
    rw [Ver, u.1, update_self, onH, hb, PMF.mem_support_pure_iff] at v
    simp only [found, hx, Option.map, Option.getD, judged, fx_bind, hb, PMF.pure_bind, fx_pure, mean_pure, ← v]
    exact ind_mono fun _ => ⟨trivial, fun m => u.2 (i.log _ m)⟩
  · rintro (x | x) s
    · exact PMF.map_comp ..
    · simp only [lowK, still, PMF.map_comp]
      rcases logged_eq (g := g) p k.2 (keyed (fun i => (id i).2) fun i => (kem i).2) x s.2 with ⟨m, rfl, q, e, e'⟩ | ⟨n, e⟩
      · rw [e', keyed, update_self, ← eq_of_heq e, PMF.map_comp, PMF.map_comp]; rfl
      · rw [e, PMF.map_comp]
        cases x with
        | sign i m => rw [keyed, keyed, update_of_ne fun c => n m (by rw [c])]; rfl
        | _ => rfl
theorem at_played (strict : Prop) (𝒜 : Adversary G I K w) (F : Result G I K w → Prop → Mem G → Prop) :
    At (do
      let id ← each G.N fun _ => I.keygen; let kem ← each G.N fun _ => K.keygen; let own ← sample (unif _)
      run call (keyed (fun i => (id i).2) fun i => (kem i).2) (front S strict (fun i => (kem i).1) own (fun i => (id i).1) 𝒜) F)
    fun g => (each G.N fun _ => onH g I.keygen).bind fun id => (each G.N fun _ => onH g K.keygen).bind fun kem =>
      (unif _).bind fun own => played S g strict 𝒜 id kem own F :=
  (At.front _ fun _ => .front _ fun _ => .front _ fun _ => at_run_call ..).congr fun g => by
    simp only [onH_each, fx_sample]; rfl
theorem toEuf_eq [Inhabited I.Sig] (𝒜 : Adversary G I K w) (p : Party G) (pk : I.PK) : toEuf S 𝒜 p pk = (do
    let id ← (each G.N fun _ => I.keygen).via fun y => call (Sum.inl y)
    let kem ← (each G.N fun _ => K.keygen).via fun y => call (Sum.inl y)
    let own ← sample (unif _)
    run (fun y => call (Sum.inl y)) (byOracle p (keyed (fun i => (id i).2) fun i => (kem i).2))
      (front S False (fun i => (kem i).1) own (update (fun i => (id i).1) p pk) 𝒜) (fun y _ _ => found p y)) := by
  rfl
theorem forges : Forges := by
  intro G I _ K S qI w 𝒜 few ap bd
  rw [add_comm]
  have e (p : Party G) : At (G := G) (I.keygen >>= fun k => (toEuf S 𝒜 p k.1).serve (I.oracle k.2) [] >>= judged k.1)
      fun g => (onH g I.keygen).bind fun k => (each G.N fun _ => onH g I.keygen).bind fun id =>
        (each G.N fun _ => onH g K.keygen).bind fun kem => (unif _).bind fun own =>
        (ran g (logged g p k.2 (keyed (fun i => (id i).2) fun i => (kem i).2)) []
          (front S False (fun i => (kem i).1) own (update (fun i => (id i).1) p k.1) 𝒜) fun y _ _ => found p y).bind
          fun r => onH g (judged k.1 r) := by
    refine At.front _ fun k => ?_
    rw [toEuf_eq]
    simp only [serve_seq, serve_oracle, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    have u (id : Party G → I.PK × I.SK) (kem : Party G → K.EK × K.DK) (own : Party G → PairKey) :=
      (at_run (V := Two (fun _ => Out) fun _ => Option I.Sig) (hash := fun y => call (Sum.inl y)) (I.oracle k.2)
        (fun _ _ => serve_call ..) (byOracle p (keyed (fun i => (id i).2) fun i => (kem i).2))
        (front S False (fun i => (kem i).1) own (update (fun i => (id i).1) p k.1) 𝒜) (fun y _ _ => found p y) []).back
        (judged k.1)
    have v := At.front (each G.N fun _ => I.keygen) fun id => At.front (each G.N fun _ => K.keygen) fun kem =>
      At.front (sample (unif _)) fun own => u id kem own
    simp only [onH_each, fx_sample] at v
    exact v
  refine le_of_le_of_eq ((at_played False 𝒜 _).le_add_sum (at_played False 𝒜 _) G.Cᶜ e fun g => ?_)
    (congrArg _ (sum_congr rfl fun p _ => (World.rom_pr _).symm))
  simp only [mean_bind]
  refine le_trans (mean_mono _ fun id _ => mean_mono _ fun kem _ => mean_mono _ fun own _ => wins_le few ap 𝒜 id kem own) ?_
  simp only [mean_add, mean_sum]
  refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
  rw [mean_each_update _ p]
  refine mean_mono _ fun k _ => mean_mono _ fun id _ => mean_mono _ fun kem _ => mean_mono _ fun own _ => ?_
  exact (forged_le ap (fun k m s => (bd.2.2.1 k m s).2) 𝒜 (mem_compl.1 hp) k id kem own).trans_eq (mean_bind ..)
end Flurry.Setup
