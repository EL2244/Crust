import Refine.GyreHelpedBatch.Proof.Play.SignBase
/-! # The three rounds of a signer -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {T : Tab c} {g : F11} {ω : Table c.p lock} {k : Book c} {s s' : Rec c} {x : Code c} {i : Fin c.N} {r : Run c.p}
  {z z' : Holder c}

/-- The parties with another signer. -/
def Code.swap (x : Code c) (i : Fin c.N) (r : Run c.p) (y : gyre_helped.key.Public × sign.Signer) : Code c :=
  { x with signers := update x.signers i (update (x.signers i) r (some y)) }
/-- A request that goes to one call of signer `i` of run `r`, which `step` specifies. -/
structure Calls (key : Keys c) (ω : Table c.p lock) (i : Fin c.N) (r : Run c.p) (a : Ask c) (reply : Except Abort Bytes → a.Reply)
    (step : ∀ {P : Setting}, Oracles → Signer P → Except Abort Bytes × Signer P) : Prop where
  absent : ∀ O' s h x, x.signers i r = none → @act c key (calls O') ω s h a x = ok (none, x)
  present : ∀ (O' : Oracles) s h x pub y P (sp : Signer P), x.signers i r = some (pub, y) → IsPublic pub P → IsSigner O' y sp →
    ∃ y', @act c key (calls O') ω s h a x = ok (some (reply (step O' sp).1), x.swap i r (pub, y')) ∧ IsSigner O' y' (step O' sp).2

theorem sign_map {α β : Type} (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := bind_tc_ok a fun x => ok (f x)
theorem calls_one [Wide] {msg b : Bytes} (hm : Small msg) (hb : Small b) :
    Calls key ω i r (.round1 i r msg b) id fun O' sp => sp.round1 O' msg b where
  absent O' s h x e := by simp only [act, e]
  present O' s h x pub y P sp e hp hx := by
    obtain ⟨v, h1, rfl, h3⟩ := slice?_small hb
    obtain ⟨m, k1, rfl, -⟩ := slice?_small hm
    obtain ⟨⟨o, y'⟩, e1, e2, e3⟩ := WP.spec_imp_exists ((((@signs _ O'.ext O' P pub (plays_ext O') hp).2 y sp hx).2.2.2 v h3).2.1 m)
    refine ⟨y', ?_, e3⟩
    simp only [act, e, h1, k1, need, bind_tc_ok]
    erw [e1]
    rw [← sign_sent e2, sign_map, bind_tc_ok]; rfl
theorem calls_two [Wide] {b : Bytes} (hb : Small b) : Calls key ω i r (.round2 i r b) id fun O' sp => sp.round2 O' b where
  absent O' s h x e := by simp only [act, e]
  present O' s h x pub y P sp e hp hx := by
    obtain ⟨v, h1, rfl, h3⟩ := slice?_small hb
    obtain ⟨⟨o, y'⟩, e1, e2, e3⟩ := WP.spec_imp_exists (((@signs _ O'.ext O' P pub (plays_ext O') hp).2 y sp hx).2.2.2 v h3).2.2.1
    refine ⟨y', ?_, e3⟩
    simp only [act, e, h1, need, bind_tc_ok]
    erw [e1]
    rw [← sign_sent e2, sign_map, bind_tc_ok]; rfl
theorem calls_three [Wide] {b : Bytes} (hb : Small b) : Calls key ω i r (.round3 i r b) id fun O' sp => sp.round3 O' b where
  absent O' s h x e := by simp only [act, e]
  present O' s h x pub y P sp e hp hx := by
    obtain ⟨v, h1, rfl, h3⟩ := slice?_small hb
    obtain ⟨⟨o, y'⟩, e1, e2, e3⟩ := WP.spec_imp_exists (((@signs _ O'.ext O' P pub (plays_ext O') hp).2 y sp hx).2.2.2 v h3).2.2.2
    refine ⟨y', ?_, e3⟩
    simp only [act, e, h1, need, bind_tc_ok]
    erw [e1]
    rw [← sign_sent e2, sign_map, bind_tc_ok]; rfl

/-- The specification's signer has the keys that the game gave it. -/
abbrev Keyed (key : Keys c) (ω : Table c.p lock) (i : Fin c.N) (r : Run c.p) (share : Layer.KeyShare lock c.N) {pk}
    (sp : Signer (c.setting r pk)) : Prop := sp.key.me = i ∧ sp.key.share = share ∧ sp.key.K = ω.key r i ∧
  sp.key.holder = (fun a => ofFn (key r (.inr i) (.inr a))) ∧ sp.key.helper = fun a => ofFn (key r (.inr i) (.inl a))
/-- The end of a step: the call gives the book's reply, and the signer's new state holds the book's. -/
theorem Calls.follows {a reply step A v h O'} (hc : Calls key ω i r a reply @step) (G : Good O key ω T k s x) (hz : k.signers i r = some z)
    (rc : Reach ω s') (ex : Extends s s') (t : Touch A i s s') (hA : ∀ a, A a → a.1.rid.run = r) (lv : z'.live = z.live)
    (is : z'.issued = z.issued) (hh : h ≠ .skip) (has : Has T (ideal O key ω g a.signer h) O') (dg : O'.digest = O.digest)
    (held : (∀ h ∈ z'.held, ∃ a d, HeldOk O key T (k.put i r z') s' i r h a d) ∧ (z'.held.map fun h => (k.put i r z').attempt h.1).Nodup)
    (main : ∀ share pk (sp : Signer (c.setting r pk)), holderKey GyreHelped.expand slots ω s i r = some (share, pk) → Keyed key ω i r share sp →
      List.Forall₂ (Same O key T k s i r) sp.held z.held → (step O' sp).1 = v ∧
        ∃ l, (step O' sp).2 = { sp with held := l } ∧ List.Forall₂ (Same O key T (k.put i r z') s' i r) l z'.held) :
    Follows' O key ω T x g a (reply v) h (k.put i r z') s' := by
  obtain ⟨hi, share, pk, hk, live, -, -, code⟩ := G.signers.ok i r z hz
  have new (x' : Code c) (h : ∀ y ∈ x'.signers i r, SignerOk O key ω T (k.put i r z') s' i r z' share pk y) :
      HolderOk O key ω T (k.put i r z') s' x' i r z' :=
    ⟨hi, share, pk, Links.holderKey_stable G.reach.core ex hk, by rw [lv, t.same.2.2.2.1]; exact live, held.1, held.2, h⟩
  refine .inr ⟨hh, O', has, ?_⟩
  rcases e : x.signers i r with _ | ⟨pub, y⟩
  · exact ⟨none, x, hc.absent O' s' h x e, by simp, G.signed hz rc ex t hA lv rfl (fun _ _ _ => rfl) (new x (by simp [e]))⟩
  obtain ⟨hp, sp, hs, ky, e1, e2, f⟩ := code _ e
  obtain ⟨y', q1, q2⟩ := hc.present O' s' h x pub y _ sp e hp (hs.congr dg)
  obtain ⟨m1, l, m2, m3⟩ := main share pk sp hk ky f
  refine ⟨_, _, q1, fun u hu => by cases hu; rw [m1], G.signed hz rc ex t hA lv rfl (fun j q ne => sign_update x.signers i r _ ne.symm)
    (new _ fun w hw => ?_)⟩
  obtain rfl : (pub, y') = w := by simpa [Code.swap] using hw
  rw [m2] at q2
  exact ⟨hp, _, q2.congr dg.symm, ky, e1.trans lv.symm, e2.trans is.symm, m3⟩
/-- A refusal that changes nothing. -/
theorem Calls.refuses {a reply step e} (hc : Calls key ω i r a reply @step) (G : Good O key ω T k s x) (hz : k.signers i r = some z)
    (main : ∀ pk (sp : Signer (c.setting r pk)), List.Forall₂ (Same O key T k s i r) sp.held z.held → step O sp = (.error e, sp)) :
    Follows' O key ω T x g a (reply (.error e)) .plain k s := by
  have put : k.put i r z = k := by rw [Book.put, ← hz, update_eq_self, update_eq_self]
  obtain ⟨-, _, _, -, -, h1, h2, -⟩ := G.signers.ok i r z hz
  have := hc.follows (g := g) (A := fun _ => False) (z' := z) (v := .error e) (h := .plain) G hz G.reach (Extends.refl s)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ (fun _ h => h.elim) rfl rfl nofun has_pure rfl (put.symm ▸ ⟨h1, h2⟩)
    fun _ pk sp _ _ f => by rw [main pk sp f, put]; exact ⟨rfl, sp.held, rfl, f⟩
  rwa [put] at this
/-- A request to a signer: no call, or the signer's step. -/
theorem did_party {fits : Prop} {f v h k'} (G : Good O key ω T k s x) (d : Did g ω T (toParty k (k.signers i r) fits f) s (v, h, k') s') :
    (h = .skip ∧ Good O key ω T k' s' x) ∨ ∃ z, k.signers i r = some z ∧ fits ∧ Did g ω T (f z) s (v, h, k') s' := by
  unfold toParty at d
  split at d
  · split at d
    · exact .inr ⟨_, by assumption, by assumption, d⟩
    · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact .inl ⟨rfl, G⟩
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact .inl ⟨rfl, G⟩
/-- The specification's attempt at a name, against the book's. -/
theorem sign_find {pk} {sp : Signer (c.setting r pk)} (f : List.Forall₂ (Same O key T k s i r) sp.held z.held) (n) :
    (sp.held[sp.place n]? = none ∧ z.held[z.place n]? = none) ∨
      ∃ u h, sp.held[sp.place n]? = some (u, h.2.2) ∧ z.held[z.place n]? = some h ∧ Same O key T k s i r (u, h.2.2) h := by
  rw [sign_place f]
  rcases sign_at f (z.place n) with e | ⟨⟨u, st⟩, h, e1, e2, e⟩
  · exact .inl e
  · obtain rfl : st = h.2.2 := e.2.2.1
    exact .inr ⟨u, h, e1, e2, e⟩
theorem sign_found {pk} {sp : Signer (c.setting r pk)} (f : List.Forall₂ (Same O key T k s i r) sp.held z.held) {n h}
    (e : z.held[z.place n]? = some h) : ∃ u, sp.held[sp.place n]? = some (u, h.2.2) ∧ Same O key T k s i r (u, h.2.2) h := by
  rcases sign_find f n with ⟨-, e'⟩ | ⟨u, h', e1, e2, q⟩
  · rw [e] at e'; cases e'
  · rw [e] at e2; cases e2; exact ⟨u, e1, q⟩
/-- An attempt of the book at a name is the model's attempt of that name. -/
theorem sign_held (G : Good O key ω T k s x) (hz : k.signers i r = some z) {n h} (e : z.held[z.place n]? = some h) :
    h.1 = n ∧ ∃ a d, k.attempt n = some a ∧ HeldOk O key T k s i r h a d := by
  obtain ⟨-, _, _, -, -, held, -⟩ := G.signers.ok i r z hz
  obtain ⟨a, d, H⟩ := held h (List.mem_of_getElem? e)
  exact ⟨place_named e, a, d, place_named e ▸ H.named.1, H⟩
theorem pad_out {pk share} {sp : Signer (c.setting r pk)} (ky : Keyed key ω i r share sp) (S : List (Fin c.N)) (d : Bytes)
    {p : Fin c.N → Bool} (hp : ∀ a, p a = true ↔ a ∈ c.Cs) : padOut O key i r S d = sp.key.pad O (S.filter p) d := by
  let f (me : Fin c.N) (ks : Fin c.N → Bytes) (l : List (Fin c.N)) : ℕ → Fq :=
    HolderKey.pad O (P := c.setting r 0) ⟨me, 0, 0, 0, ks, fun _ => []⟩ l d
  have one {me me' ks ks' l l'} (e1 : me = me') (e2 : ks = ks') (e3 : l = l') : f me ks l = f me' ks' l' := by rw [e1, e2, e3]
  exact one ky.1.symm ky.2.2.2.1.symm (List.filter_congr fun a _ => Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (_)).trans (hp a).symm))

/-! ## The replies -/
section Replies
variable {P : Setting} {y : HolderKey P} {C A : Finset (Fin P.N)} {S : List (Fin P.N)} {sh sh' : Share P.N} {ks d pad}
  (hj : y.me ∈ S) (hC : y.me ∉ C) (fl : sh.flat S = sh'.flat S) (hk : y.holder = ks) (hA : S.toFinset = A)
  (hp : pad = y.pad O (S.filter (· ∈ C)) d)
include hj hC fl hk hA hp
theorem reply_one (u : Pairs P.N (Fin 308 → Fq)) :
    send1 sh (fun n => y.pad (during O C y.me ks d (fun a b => ofFn (u a b)) 0 0) S d n) =
      send1 sh' (padsOf (A \ C) u y.me) + fun n : Fin 308 => pad n := by
  subst hk hA hp
  refine (congrArg (send1 sh) (pad_one hj hC u)).trans ?_
  simp only [send1, add_assoc, (sign_flat fl).2.2.1]
theorem reply_two (u : Pairs P.N (Vec 5 Fq × Vec 6 Fq)) (sk sk') (e : sk = sk') (M ch) :
    let own := y.pad (during O C y.me ks d (fun a b => ofFn (u a b).1 ++ ofFn (u a b).2) 0 0) S d
    send2 S.toFinset y.me sh sk M ch (fun n => own n, fun n => own (1280 + n)) =
      send2 A y.me sh' sk' M ch (padsOf (A \ C) u y.me) + (fun n : Fin (5 * 256) => pad n, fun n : Fin (6 * 256) => pad (1280 + n)) := by
  subst hk hA hp e
  refine (congrArg (send2 _ _ sh _ _ _) (pad_two hj hC u)).trans ?_
  simp only [send2, add_assoc, (sign_flat fl).1, (sign_flat fl).2.1]
theorem reply_three (u : Pairs P.N (Third P.N)) (sk sk') (e : sk = sk') (K K') (e' : K = K') (G ch t v) :
    let O' := during O C y.me ks d (fun a b => Third.flat S (u a b)) g G
    Third.flat S (send3 S.toFinset y.me sh sk K (y.seed O' d) (unlocking O' d y.me (y.seed O' d)) ch t v (.of S (y.pad O' S d))) =
      Third.flat S (send3 A y.me sh' sk' K' g G ch t v (padsOf (A \ C) u y.me) + .of S pad) := by
  subst hk hA hp e e'
  intro O'
  rw [during_seed, during_lock, sign_send3 fl]
  have := pad_three (O := O) (d := d) (g := g) (G := G) hj hC u (send3 S.toFinset y.me sh' sk K g G ch t v 0)
  simpa only [send3, add_zero] using this
end Replies

theorem step_round1 [Wide] (i : Fin c.N) (r : Run c.p) (msg b : Bytes) : Step O key (.round1 i r msg b) := by
  intro ω T k s x g v h k' s' G d
  have rc := d.reach G.reach
  rcases did_party G d with e | ⟨z, hz, ⟨hm, hb⟩, d⟩
  · exact .inl e
  have hc := calls_one (key := key) (ω := ω) (i := i) (r := r) hm hb
  unfold round1 at d
  rcases e1 : read request1 b with _ | ⟨n, named⟩ <;> rw [e1] at d <;> simp only [] at d
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
    exact hc.refuses G hz fun _ sp _ => by simp only [Signer.round1, e1]
  by_cases ne : named ≠ msg
  · rw [if_pos ne] at d
    obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
    exact hc.refuses G hz fun _ sp _ => by simp only [Signer.round1, e1, if_pos ne]
  rw [if_neg ne] at d
  obtain rfl : named = msg := not_not.1 ne
  have step (hno : ∀ S, z.held[z.place n]? ≠ some (n, S, .held)) : Follows' O key ω T x g (.round1 i r named b) (.error .Step) .plain k s :=
    hc.refuses G hz fun _ sp f => by
      rcases sign_find f n with ⟨e, -⟩ | ⟨u, ⟨n', S, st⟩, e, e', -⟩
      · simp only [Signer.round1, e1, e, ne_eq, not_true, if_false]
      · obtain rfl : n' = n := place_named e'
        cases st
        · exact absurd e' (hno S)
        all_goals simp only [Signer.round1, e1, e, ne_eq, not_true, if_false]
  rcases e2 : z.held[z.place n]? with _ | ⟨n', S, st⟩
  · rw [e2] at d; obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  obtain rfl : n' = n := place_named e2
  obtain ⟨-, a, dd, e3, H⟩ := sign_held G hz e2
  rw [e2, e3] at d
  cases st
  rotate_left
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  obtain ⟨w, s₁, d1, d⟩ := did_bind.1 d
  obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
  obtain ⟨hi, -, -, -, -, held, nd, -⟩ := G.signers.ok i r z hz
  obtain ⟨u, q, rfl, rfl⟩ := sign_one H.took H.pub hi H.stage.1 (did_move.1 d1)
  have t : Touch (· = a) i s { s with msg1 := update s.msg1 a (update (s.msg1 a) i (some named)) } :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ne => ⟨sign_update _ _ _ _ ne, rfl, rfl⟩⟩
  refine hc.follows G hz rc.1 rc.2 t (fun _ e => e ▸ H.named.2) rfl rfl nofun ((has_raw q).map _) rfl
    (sign_set (st := .first named) held nd e2 H t (by rfl) ⟨H.named, H.signers, H.took, H.pub, ⟨by simp [Stage.msg], H.stage.2⟩, H.cached⟩) fun share pk sp hk ky f => ?_
  obtain ⟨u', f1, f2⟩ := sign_found f e2
  obtain rfl : u'.id = n' := f2.1
  obtain rfl : u'.S = S := f2.2.1
  obtain ⟨rfl, k2, k3, k4, k5⟩ := id ky
  rw [round1_ok e1 f1]
  refine ⟨congrArg (fun x => Except.ok (wire (ofFn x))) ?_, _, rfl, ?_⟩
  · exact reply_one (P := c.setting r pk) H.signers.2 hi (f2.2.2.2 _ _ H).2 k4 H.signers.1 (pad_out ky _ _ fun _ => @decide_eq_true_iff _ (_)) u
  · rw [sign_place f]; exact forall₂_set' (sign_same held (by rfl) f) _ (f2.set H (by rfl))

theorem step_round2 [Wide] (i : Fin c.N) (r : Run c.p) (b : Bytes) : Step O key (.round2 i r b) := by
  intro ω T k s x g v h k' s' G d
  have rc := d.reach G.reach
  rcases did_party G d with e | ⟨z, hz, hb, d⟩
  · exact .inl e
  have hc := calls_two (key := key) (ω := ω) (i := i) (r := r) hb
  unfold round2 at d
  rcases e1 : read request2 b with _ | ⟨n, ee⟩ <;> rw [e1] at d <;> simp only [] at d
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
    exact hc.refuses G hz fun _ sp _ => by simp only [Signer.round2, e1]
  have step (hno : ∀ S m, z.held[z.place n]? ≠ some (n, S, .first m)) : Follows' O key ω T x g (.round2 i r b) (.error .Step) .plain k s :=
    hc.refuses G hz fun _ sp f => by
      rcases sign_find f n with ⟨e, -⟩ | ⟨u, ⟨n', S, st⟩, e, e', -⟩
      · simp only [Signer.round2, e1, e]
      · obtain rfl : n' = n := place_named e'
        cases st
        rotate_left
        · exact absurd e' (hno S _)
        all_goals simp only [Signer.round2, e1, e]
  rcases e2 : z.held[z.place n]? with _ | ⟨n', S, st⟩
  · rw [e2] at d; obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  obtain rfl : n' = n := place_named e2
  obtain ⟨-, a, dd, e3, H⟩ := sign_held G hz e2
  rw [e2, e3] at d
  rcases st with _ | msg | _
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  swap
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  obtain ⟨w, s₁, d1, d⟩ := did_bind.1 d
  obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
  obtain ⟨hi, share₀, pk₀, hk₀, -, held, nd, -⟩ := G.signers.ok i r z hz
  obtain ⟨u, q, rfl, rfl⟩ := sign_two (r := r) H.took H.pub H.stage.1 (H.named.2.symm ▸ hk₀) H.stage.2.1 (did_move.1 d1)
  have t : Touch (· = a) i s { s with e2 := update s.e2 a (update (s.e2 a) i (some ee)) } :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ne => ⟨rfl, sign_update _ _ _ _ ne, rfl⟩⟩
  refine hc.follows G hz rc.1 rc.2 t (fun _ e => e ▸ H.named.2) rfl rfl nofun ((has_raw q).map _) rfl
    (sign_set (st := .second msg ee) held nd e2 H t (by rfl) ⟨H.named, H.signers, H.took, H.pub, ⟨H.stage.1, by show update s.e2 a _ a i = _; rw [update_self, update_self]; rfl, H.stage.2.2⟩, H.cached⟩)
    fun share pk sp hk ky f => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk₀.symm.trans hk))
  obtain ⟨u', f1, f2⟩ := sign_found f e2
  obtain rfl : u'.id = n' := f2.1
  obtain rfl : u'.S = S := f2.2.1
  obtain ⟨rfl, k2, k3, k4, k5⟩ := id ky
  obtain ⟨rfl, fl⟩ := f2.2.2.2 _ _ H
  rw [round2_ok e1 f1]
  refine ⟨congrArg (fun x : Vec 5 Fq × Vec 6 Fq => Except.ok (wire (ofFn x.1 ++ ofFn x.2))) ?_, _, rfl, ?_⟩
  · exact reply_two (P := c.setting r pk₀) H.signers.2 hi fl k4 H.signers.1 (pad_out ky _ _ fun _ => @decide_eq_true_iff _ (_)) u _ _ k2 _ _
  · rw [sign_place f]; exact forall₂_set' (sign_same held (by rfl) f) _ (f2.set H (by rfl))

theorem step_round3 [Wide] (i : Fin c.N) (r : Run c.p) (b : Bytes) : Step O key (.round3 i r b) := by
  intro ω T k s x g v h k' s' G d
  have rc := d.reach G.reach
  rcases did_party G d with e | ⟨z, hz, hb, d⟩
  · exact .inl e
  have hc := calls_three (key := key) (ω := ω) (i := i) (r := r) hb
  unfold round3 at d
  rcases e1 : read request3 b with _ | ⟨n, psi, psi'⟩ <;> rw [e1] at d <;> simp only [] at d
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e
    exact hc.refuses G hz fun _ sp _ => by simp only [Signer.round3, e1]
  have step (hno : ∀ S m e, z.held[z.place n]? ≠ some (n, S, .second m e)) :
      Follows' O key ω T x g (.round3 i r b) (.error .Step) .plain k s :=
    hc.refuses G hz fun _ sp f => by
      rcases sign_find f n with ⟨e, -⟩ | ⟨u, ⟨n', S, st⟩, e, e', -⟩
      · simp only [Signer.round3, e1, e]
      · obtain rfl : n' = n := place_named e'
        cases st
        rotate_left 2
        · exact absurd e' (hno S _ _)
        all_goals simp only [Signer.round3, e1, e]
  rcases e2 : z.held[z.place n]? with _ | ⟨n', S, st⟩
  · rw [e2] at d; obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  obtain rfl : n' = n := place_named e2
  obtain ⟨-, a, dd, e3, H⟩ := sign_held G hz e2
  rw [e2, e3] at d
  rcases st with _ | _ | ⟨msg, ee⟩
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  · obtain ⟨e, rfl⟩ := did_pure.1 d; cases e; exact step fun S => by simp [e2]
  obtain ⟨w, s₁, d1, d⟩ := did_bind.1 d
  obtain ⟨hi, share₀, pk₀, hk₀, -, held, nd, -⟩ := G.signers.ok i r z hz
  obtain ⟨rfl, res⟩ := sign_three (r := r) H.took H.pub H.stage.1 (H.named.2.symm ▸ hk₀) H.stage.2.1 H.stage.2.2 (did_move.1 d1)
  have t : Touch (· = a) i s { s with v3 := update s.v3 a (update (s.v3 a) i (some (psi, psi'))) } :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ne => ⟨rfl, rfl, sign_update _ _ _ _ ne⟩⟩
  split at res
  · rename_i pass
    obtain ⟨GG, u, q0, q, rfl⟩ := res
    obtain ⟨e, e'⟩ := did_pure.1 d; cases e; subst e'
    refine hc.follows G hz rc.1 rc.2 t (fun _ e => e ▸ H.named.2) rfl rfl nofun ((has_raw q0).bind ((has_raw q).bind has_pure)) rfl
      (sign_drop held nd e2 H t (by rfl)) fun share pk sp hk ky f => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk₀.symm.trans hk))
    obtain ⟨u', f1, f2⟩ := sign_found f e2
    obtain rfl : u'.id = n' := f2.1
    obtain rfl : u'.S = S := f2.2.1
    obtain ⟨rfl, k2, k3, k4, k5⟩ := id ky
    obtain ⟨rfl, fl⟩ := f2.2.2.2 _ _ H
    rw [round3_ok e1 f1]
    refine ⟨(if_pos pass).trans (congrArg (fun x => Except.ok (wire x)) ?_), _, rfl, ?_⟩
    · exact reply_three (P := c.setting r pk₀) H.signers.2 hi fl k4 H.signers.1 (pad_out ky _ _ fun _ => @decide_eq_true_iff _ (_)) u _ _ k2 _ _
        (k3.trans (congrArg (ω.key · _) H.named.2.symm)) _ _ _ _
    · rw [sign_place f]; exact sign_erase (sign_same held (by rfl) f) _
  · rename_i pass
    subst res
    obtain ⟨e, e'⟩ := did_pure.1 d; cases e; subst e'
    refine hc.follows G hz rc.1 rc.2 t (fun _ e => e ▸ H.named.2) rfl rfl nofun has_pure rfl
      (sign_drop held nd e2 H t (by rfl)) fun share pk sp hk ky f => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk₀.symm.trans hk))
    obtain ⟨u', f1, f2⟩ := sign_found f e2
    obtain ⟨rfl, fl⟩ := f2.2.2.2 _ _ H
    rw [round3_ok e1 f1]
    exact ⟨if_neg pass, _, rfl, by rw [sign_place f]; exact sign_erase (sign_same held (by rfl) f) _⟩
end Refine.GyreHelpedBatch.Play
