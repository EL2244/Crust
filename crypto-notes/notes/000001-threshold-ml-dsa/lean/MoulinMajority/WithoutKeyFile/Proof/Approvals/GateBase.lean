import Shared.Games.Base.Mean
import MoulinMajority.Proof.BytePack
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
open MoulinMajority.Byte
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β σ Q : Type} {R : Q → Type}

theorem path_bind {act : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {z b z'} :
    Path act (p >>= f) z b z' ↔ ∃ a z₁, Path act p z a z₁ ∧ Path act (f a) z₁ b z' := by
  induction p generalizing z with
  | ret a => exact ⟨fun u => ⟨a, z, ⟨rfl, rfl⟩, u⟩, fun ⟨_, _, ⟨e, e'⟩, u⟩ => by subst e e'; exact u⟩
  | draw p g ih => exact ⟨fun ⟨c, u⟩ => let ⟨a, z₁, v, w⟩ := (ih c).1 u; ⟨a, z₁, ⟨c, v⟩, w⟩,
      fun ⟨a, z₁, ⟨c, v⟩, w⟩ => ⟨c, (ih c).2 ⟨a, z₁, v, w⟩⟩⟩
  | ask x g ih => exact ⟨fun ⟨y, z₀, t, u⟩ => let ⟨a, z₁, v, w⟩ := (ih y).1 u; ⟨a, z₁, ⟨y, z₀, t, v⟩, w⟩,
      fun ⟨a, z₁, ⟨y, z₀, t, v⟩, w⟩ => ⟨y, z₀, t, (ih y).2 ⟨a, z₁, v, w⟩⟩⟩

variable (k : Kit G) (o : Oracles) (h : Bytes → Dig)
def Wp (p : D G β) (d : Hosts G) (z : St G) (P : Option β → Hosts G → St G → Prop) : Prop :=
  ∀ r d' z', Path (Makes k o h) (p d) z (r, d') z' → P r d' z'
variable {k o h} {d : Hosts G} {z : St G} {P : Option β → Hosts G → St G → Prop}
theorem wp_ret {r : Option β} {d' : Hosts G} {p : D G β} (e : p d = .ret (r, d')) : Wp k o h p d z P ↔ P r d' z :=
  ⟨fun u => u r d' z (e ▸ ⟨rfl, rfl⟩), fun u r₁ d₁ z₁ v => by rw [e] at v; obtain ⟨e₁, rfl⟩ := v; cases e₁; exact u⟩
theorem wp_pure (a : β) : Wp k o h (pure a) d z P ↔ P (some a) d z := wp_ret rfl
theorem wp_failure : Wp k o h failure d z P ↔ P none d z := wp_ret rfl
theorem wp_get {P} : Wp k o h get d z P ↔ P (some d) d z := wp_ret rfl
theorem wp_set {P} (d' : Hosts G) : Wp k o h (set d') d z P ↔ P (some ⟨⟩) d' z := wp_ret rfl
theorem wp_modify {P} (f : Hosts G → Hosts G) : Wp k o h (modify f) d z P ↔ P (some ⟨⟩) (f d) z := wp_ret rfl
theorem wp_need {P} (c : Prop) : Wp k o h (need c) d z P ↔ (c → P (some ()) d z) ∧ (¬ c → P none d z) := by
  unfold need; split_ifs with u <;> simp [wp_pure, wp_failure, u]
theorem wp_bind (p : D G α) (f : α → D G β) : Wp k o h (p >>= f) d z P ↔
    Wp k o h p d z fun r d₁ z₁ => match r with | some a => Wp k o h (f a) d₁ z₁ P | none => P none d₁ z₁ := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  unfold Wp; rw [e]; simp only [path_bind]
  constructor
  · intro u r d₁ z₁ v; cases r
    · exact u _ _ _ ⟨_, _, v, rfl, rfl⟩
    · exact fun r' d' z' w => u _ _ _ ⟨_, _, v, w⟩
  · rintro u r d' z' ⟨⟨r₁, d₁⟩, z₁, v, w⟩; have := u _ _ _ v; cases r₁
    · obtain ⟨e₁, rfl⟩ := w; cases e₁; exact this
    · exact this _ _ _ w
theorem wp_map (f : α → β) (p : D G α) : Wp k o h (f <$> p) d z P ↔ Wp k o h p d z fun r => P (r.map f) := by
  rw [← bind_pure_comp, wp_bind]
  exact forall₃_congr fun r _ _ => imp_congr_right fun _ => by cases r <;> simp [wp_pure]
theorem wp_pass (x : ByteMove G) (f : x.Reply → Option β) : Wp k o h (pass x f) d z P ↔ ∀ y z', Makes k o h x z y z' → P (f y) d z' :=
  ⟨fun u y z' v => u _ _ _ ⟨y, z', v, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, v, e, e'⟩ => by cases e; cases e'; exact u _ _ v⟩
theorem makes_ora {x y z'} : Makes k o h (.ora x) z y z' ↔ y = o x ∧ z' = z :=
  ⟨fun ⟨_, _, ⟨a, b⟩, c, e⟩ => ⟨(Prod.mk.inj c).1.trans a, Prod.ext (Prod.mk.inj c).2 (e.trans b)⟩, fun ⟨a, b⟩ => by subst a b; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩⟩
theorem makes_hash {x y z'} : Makes k o h (.fn (.hash x)) z y z' ↔ y = h x ∧ z' = z :=
  ⟨fun ⟨_, _, ⟨a, b⟩, c, e⟩ => ⟨(Prod.mk.inj c).1.trans a, Prod.ext (Prod.mk.inj c).2 (e.trans b)⟩, fun ⟨a, b⟩ => by subst a b; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩⟩
theorem wp_ora (x : Ora) {P : Option x.Ans → Hosts G → St G → Prop} : Wp k o h (ora x) d z P ↔ P (some (o x)) d z := by
  rw [ora, wp_pass]; simp only [makes_ora]
  exact ⟨fun u => u _ _ ⟨rfl, rfl⟩, fun u _ _ ⟨a, b⟩ => by subst a b; exact u⟩
theorem wp_a (x) {P : Option Mat → Hosts G → St G → Prop} : Wp (β := Mat) k o h (ora (.a x)) d z P ↔ P (some (o (.a x))) d z := wp_ora _
theorem wp_h (x) {P : Option Out → Hosts G → St G → Prop} : Wp (β := Out) k o h (ora (.h x)) d z P ↔ P (some (o (.h x))) d z := wp_ora _
def Hosts.saw (d : Hosts G) (l : List Bytes) : Hosts G := { d with seen := l ++ d.seen }
theorem wp_hashed {P} (w : String) (parts : List Bytes) :
    Wp k o h (hashed w parts) d z P ↔ P (some (hashOf h w parts)) (d.saw [encode (label w :: parts)]) z :=
  ⟨fun u => u _ _ _ ⟨_, _, makes_hash.2 ⟨rfl, rfl⟩, rfl, rfl⟩, fun u r d' z' ⟨y, z₁, v, e, e'⟩ => by
    obtain ⟨rfl, rfl⟩ := makes_hash.1 v; cases e; cases e'; exact u⟩
theorem wp_ite {c : Prop} [Decidable c] (p q : D G β) : Wp k o h (if c then p else q) d z P ↔
    (c → Wp k o h p d z P) ∧ (¬ c → Wp k o h q d z P) := by split_ifs with u <;> simp [u]

variable (o h) in
def keyIn (r : Report) : Bytes := encode (label "key" :: keyParts o h r.rho r.t)
variable (o) in
def imageIn (r : Report) : Bytes := encode [label "image", imageOf' o r.rho r.t]
def holdsIn (r : Report) : Bytes := encode [label "holds", r.write]
variable (h) in
def holdsOf (r : Report) : Bytes := 255 :: hashOf h "holds" [r.write]
theorem wp_keyHash {P} (r : Report) : Wp k o h r.keyHash d z P ↔ P (some (keyOf o h r.rho r.t)) (d.saw [keyIn o h r, imageIn o r]) z := by
  simp only [Report.keyHash, wp_bind, wp_a, wp_hashed]; rfl
theorem wp_holding {P} (r : Report) : Wp k o h (holding r) d z P ↔ P (some (holdsOf h r)) (d.saw [holdsIn r]) z := by
  simp only [holding, wp_map, wp_hashed]; rfl
variable (o) in
def Verifies (pk : PK) (m : Bytes) (s : Sig) : Prop := let H (y : Bytes) : Out := o (.h y)
  let mu := take 64 (H (take 64 (H pk.encode) ++ m))
  size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H (mu ++ w1Encode fun i =>
    useHint (s.h i) ((pk.A.app s.z - scale (sampleInBall (H s.ct)) fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)))
variable (o h) in
def Takes' (f : File) : Prop := f.1.Reads ∧ Verifies o ⟨f.1.rho, o (.a f.1.rho), high f.1.t⟩ (holdsOf h f.1) f.2
theorem wp_certified {P} (f : File) : Wp k o h (certified f) d z P ↔ P (some (decide (Takes' o h f))) (d.saw [holdsIn f.1]) z := by
  simp only [certified, verify, recompute, digest, wp_bind, wp_holding, wp_a, wp_h, wp_pure]
  exact iff_of_eq (congrArg (fun b => P (some b) _ z) (decide_eq_decide.2 Iff.rfl))

theorem encode_head {a a' : Bytes} {l l' : List Bytes} (u : a.length < 2 ^ 100) (u' : a'.length < 2 ^ 100)
    (e : encode (a :: l) = encode (a' :: l')) : a = a' ∧ encode l = encode l' := by
  have big : 2 ^ 100 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  rw [encode_cons, encode_cons] at e
  simp only [List.cons_append, List.cons.injEq, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := e
  have n1 : lenBytes a.length = lenBytes a'.length := by
    have := congrArg Fin.val e1
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (lenBytes_lt (u.trans big)), Nat.mod_eq_of_lt (lenBytes_lt (u'.trans big))] using this
  rw [n1] at e2
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by simp [le_length])
  have e5 := le_inj (n1 ▸ lt_lenBytes a.length) (lt_lenBytes a'.length) (List.reverse_injective e3)
  exact List.append_inj e4 (by omega)
theorem encode_start : ∀ {p p' l l' : List Bytes}, (∀ a ∈ p, a.length < 2 ^ 100) → (∀ a ∈ p', a.length < 2 ^ 100) →
    encode (p ++ l) = encode (p' ++ l') → p <+: p' ∨ p' <+: p
  | [], _, _, _, _, _, _ => .inl List.nil_prefix
  | _ :: _, [], _, _, _, _, _ => .inr List.nil_prefix
  | a :: p, a' :: p', l, l', u, u', e => by
    obtain ⟨rfl, e'⟩ := encode_head (u _ List.mem_cons_self) (u' _ List.mem_cons_self) e
    simpa using encode_start (fun _ m => u _ (List.mem_cons_of_mem _ m)) (fun _ m => u' _ (List.mem_cons_of_mem _ m)) e'
theorem label_short {w : String} (u : w.length < 100 := by decide) : (label w).length < 2 ^ 100 := by
  simp only [label, text, List.length_map, String.length_toList, String.length_append]
  have : "moulin-m/1/".length = 11 := by decide
  omega
theorem hashOf_length (w : String) (l : List Bytes) : (hashOf h w l).length = 64 := by simp [hashOf]
theorem same_input {l : List Bytes} (n : ¬ Clash h l) {w w' p p'} (m : encode (label w :: p) ∈ l) (m' : encode (label w' :: p') ∈ l)
    (e : hashOf h w p = hashOf h w' p') : encode (label w :: p) = encode (label w' :: p') :=
  by_contra fun u => n ⟨_, m, _, m', u, List.ofFn_injective e⟩
theorem packT_inj {T T' : Vec 6 Fq} (e : pack [(true, 1536)] (ofQ (nth T)) = pack [(true, 1536)] (ofQ (nth T'))) : T = T' := by
  have := congrArg (unpack [(true, 1536)]) e
  rw [unpack_pack, unpack_pack] at this
  funext i
  have u := congrArg (fun v : Vals => (v i).2) this
  have : i.val < 1536 := i.2
  simpa [cut, Form.span, span, ofQ, nth, this] using u
theorem packT_short (T : Vec 6 Fq) : (pack [(true, 1536)] (ofQ (nth T))).length < 2 ^ 100 := by
  rw [pack_length]; decide
theorem key_inj {l : List Bytes} (n : ¬ Clash h l) {r r' : Report} (m : keyIn o h r ∈ l) (m' : keyIn o h r' ∈ l)
    (e : keyOf o h r.rho r.t = keyOf o h r'.rho r'.t) : r.rho = r'.rho ∧ r.t = r'.t := by
  have e1 := (encode_head label_short label_short (same_input n m m' e)).2
  obtain ⟨e2, e3⟩ := encode_head (by simp) (by simp) e1
  exact ⟨List.ofFn_injective e2, packT_inj (encode_head (packT_short _) (packT_short _) e3).1⟩
theorem write_inj {r r' : Report} (u : r.Reads) (u' : r'.Reads) (e : r.write = r'.write) : r = r' := by
  obtain ⟨a, b, c⟩ := u; obtain ⟨a', b', c'⟩ := u'
  obtain ⟨e1, e⟩ := encode_head (by omega) (by omega) e
  obtain ⟨e2, e⟩ := encode_head (by omega) (by omega) e
  obtain ⟨e3, e⟩ := encode_head (by simp) (by simp) e
  obtain ⟨e4, e⟩ := encode_head (packT_short _) (packT_short _) e
  obtain ⟨-, e⟩ := encode_head (by decide) (by decide) e
  obtain ⟨e5, -⟩ := encode_head (by rcases c with c | c <;> simp [c]) (by rcases c' with c | c <;> simp [c]) e
  have e3 := List.ofFn_injective e3; have e4 := packT_inj e4
  cases r; cases r'; cases e1; cases e2; cases e3; cases e4; cases e5; rfl
theorem write_short {r : Report} (u : r.Reads) : r.write.length < 2 ^ 100 := by
  obtain ⟨a, b, c⟩ := u
  have p : (pack [(true, 1536)] (ofQ (nth r.t))).length = 4416 := by rw [pack_length]; decide
  have t : (text "moulin-m-1").length = 10 := by decide
  have (n : ℕ) (u : n < 2 ^ 13) : lenBytes n ≤ 3 := by
    unfold lenBytes
    rcases Nat.eq_zero_or_pos n with rfl | v
    · simp
    · have : (8 * n).log2 < 16 := (Nat.log2_lt (by omega)).2 (by omega)
      omega
  have c' : r.origin.length ≤ 64 := by rcases c with c | c <;> simp [c]
  simp only [Report.write, encode_cons, encode_nil, List.length_append, List.length_cons, List.length_reverse, le_length, a, b, p, t,
    List.length_ofFn, List.length_nil]
  have h1 := this 64 (by norm_num); have h2 := this 32 (by norm_num); have h3 := this 4416 (by norm_num)
  have h4 := this 10 (by norm_num); have h5 := this r.origin.length (by omega)
  omega
theorem holds_inj {l : List Bytes} (n : ¬ Clash h l) {r r' : Report} (u : r.Reads) (u' : r'.Reads) (m : holdsIn r ∈ l) (m' : holdsIn r' ∈ l)
    (e : holdsOf h r = holdsOf h r') : r = r' :=
  write_inj u u' (encode_head (write_short u) (write_short u')
    (encode_head label_short label_short (same_input n m m' (List.cons.inj e).2)).2).1
end MoulinMajority.WithoutKeyFile.Approvals
