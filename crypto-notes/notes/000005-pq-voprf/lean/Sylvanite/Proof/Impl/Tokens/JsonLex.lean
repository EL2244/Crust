import Sylvanite.Gen.Tokens.Json
import Sylvanite.Proof.Impl.Tokens.TextBase
/-! The lexer of json.rs computes its model. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok.Text
open Sylvanite.Tok Sylvanite.Tok.Json

attribute [-simp] bytesV_cons

@[step] theorem within_spec (x lo hi : U8) :
    json.within x lo hi ⦃ r => r = true ↔ lo.val ≤ x.val ∧ x.val ≤ hi.val ⦄ := by
  unfold json.within
  split <;> simp <;> scalar_tac

def u3 (s : U8 × U8 × U8) : ℕ × ℕ × ℕ := (s.1.val, s.2.1.val, s.2.2.val)

@[step] theorem lead_spec (c : U8) : json.lead c ⦃ r => r.map u3 = lead c.val ⦄ := by
  unfold json.lead
  step*
  any_goals (split <;> simp only [bind_tc_ok] <;> step*)
  all_goals (simp_all [lead, u3, u8_eq] <;> grind)

@[step] theorem utf8_step_spec (s) (c : U8) :
    json.utf8_step s c ⦃ r => r.map u3 = utf8Step (s.map u3) c.bv ⦄ := by
  unfold json.utf8_step utf8Step
  rcases s with _ | ⟨n, lo, hi⟩
  · simp
  · simp only [Option.map_some, Option.bind_some, u3, u8_toNat]
    step* <;> simp_all [u3, u8_eq]

@[step] theorem is_utf8_spec (t : Slice U8) : json.is_utf8 t ⦃ r => r = isUtf8 (bytesV t.val) ⦄ := by
  have l : json.is_utf8_loop t (some (0#u8, 128#u8, 191#u8)) 0#usize ⦃ r =>
      r.map u3 = (bytesV t.val).foldl utf8Step (some (0, 0x80, 0xbf)) ⦄ := by
    unfold json.is_utf8_loop
    apply loop.spec_decr_nat (fun p => t.length - p.2.val)
      (fun p => p.2.val ≤ t.length ∧ p.1.map u3 = (bytesV (t.val.take p.2.val)).foldl utf8Step (some (0, 0x80, 0xbf)))
    · rintro ⟨g, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold json.is_utf8_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i3_post, bytesV_take_succ _ _ (by scalar_tac), List.foldl_append, ← h2, s1_post, i2_post]; rfl
      · rwa [show i.val = t.val.length by scalar_tac, List.take_length] at h2
    · exact ⟨by simp, rfl⟩
  unfold json.is_utf8 isUtf8
  step with l as ⟨s, hs⟩
  rw [← hs]
  rcases s with _ | ⟨n, lo, hi⟩ <;> simp [u3, u8_eq]

@[step] theorem number_step_spec (s c : U8) : json.number_step s c ⦃ r => r.val = numberStep s.val c.bv ⦄ := by
  unfold json.number_step numberStep
  simp only [u8_toNat]
  step* <;> simp_all [u8_eq] <;> grind

@[step] theorem is_number_spec (t : Slice U8) : json.is_number t ⦃ r => r = isNumber (bytesV t.val) ⦄ := by
  have l : json.is_number_loop t 0#u8 0#usize ⦃ r => r.val = (bytesV t.val).foldl numberStep 0 ⦄ := by
    unfold json.is_number_loop
    apply loop.spec_decr_nat (fun p => t.length - p.2.val)
      (fun p => p.2.val ≤ t.length ∧ p.1.val = (bytesV (t.val.take p.2.val)).foldl numberStep 0)
    · rintro ⟨g, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold json.is_number_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i3_post, bytesV_take_succ _ _ (by scalar_tac), List.foldl_append, ← h2, s1_post, i2_post]; rfl
      · rwa [show i.val = t.val.length by scalar_tac, List.take_length] at h2
    · exact ⟨by simp, rfl⟩
  unfold json.is_number isNumber
  step with l as ⟨s, hs⟩
  rw [← hs]
  step* <;> simp_all [u8_eq]

@[step] theorem is_word_spec (c : U8) : json.is_word c ⦃ r => r = isWord c.val ⦄ := by
  unfold json.is_word isWord
  step*

def pieceV : json.Piece → Piece
  | .Mark c => .mark c.val
  | .Text s => .text (bytesV s.val)
  | .Num n => .num n.val
  | .Other => .other

def lexV (x : json.Lexer) : Lexer := ⟨x.mode.val, x.code.val, bytesV x.text.val, x.out.val.map pieceV⟩

/-- The sizes after `n` bytes. -/
def Small (x : json.Lexer) (n : ℕ) : Prop := x.text.length ≤ n ∧ x.out.length ≤ 2 * n

@[step] theorem end_word_spec (x : json.Lexer) (h : x.out.length < Usize.max) :
    json.end_word x ⦃ r => lexV r = endWord (lexV x) ∧ r.text.length = 0 ∧ r.out.length ≤ x.out.length + 1 ⦄ := by
  unfold json.end_word
  have a : bytesV [116#u8, 114#u8, 117#u8, 101#u8] = ascii "true" := by decide
  have b : bytesV [102#u8, 97#u8, 108#u8, 115#u8, 101#u8] = ascii "false" := by decide
  have c : bytesV [110#u8, 117#u8, 108#u8, 108#u8] = ascii "null" := by decide
  step as ⟨n, hn⟩
  apply WP.spec_bind (Pₘ := fun p => lexV ⟨p.1, x.code, alloc.vec.Vec.new U8, p.2⟩ = endWord (lexV x) ∧
    p.2.length ≤ x.out.length + 1)
  · unfold endWord
    step* <;> simp_all [lexV, pieceV, bytesV_nil]
  · rintro ⟨i, v⟩ ⟨h1, h2⟩
    exact (WP.spec_ok _).2 ⟨h1, rfl, h2⟩

@[step] theorem between_spec (x : json.Lexer) (c : U8) (h : x.out.length < Usize.max) (h' : x.text.length < Usize.max) :
    json.between x c ⦃ r => lexV r = between (lexV x) c.bv ∧ r.text.length ≤ x.text.length + 1 ∧
      r.out.length ≤ x.out.length + 1 ⦄ := by
  unfold json.between between
  simp only [u8_toNat]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | simp_all [lexV, pieceV, bytesV]

@[step] theorem in_word_spec (x : json.Lexer) (c : U8) (h : x.out.length + 1 < Usize.max)
    (h' : x.text.length < Usize.max) :
    json.in_word x c ⦃ r => lexV r = inWord (lexV x) c.bv ∧ r.text.length ≤ x.text.length + 1 ∧
      r.out.length ≤ x.out.length + 2 ⦄ := by
  unfold json.in_word inWord
  simp only [u8_toNat]
  step*
  · simp_all [lexV, bytesV]
  · rw [← x1_post, if_neg (by simp_all), if_pos (by simp only [lexV]; scalar_tac)]
    exact ⟨r_post, by omega, by omega⟩
  · rw [← x1_post, if_neg (by simp_all), if_neg (by simp only [lexV]; scalar_tac)]
    exact ⟨rfl, by omega, by omega⟩

@[step] theorem in_string_spec (x : json.Lexer) (c : U8) (h : x.out.length < Usize.max)
    (h' : x.text.length < Usize.max) :
    json.in_string x c ⦃ r => lexV r = inString (lexV x) c.bv ∧ r.text.length ≤ x.text.length + 1 ∧
      r.out.length ≤ x.out.length + 1 ⦄ := by
  unfold json.in_string inString
  simp only [u8_toNat]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | simp_all [lexV, pieceV, bytesV]

@[step] theorem unescape_spec (c : U8) : json.unescape c ⦃ r => r.val = unescape c.val ⦄ := by
  unfold json.unescape unescape
  step*

@[step] theorem in_escape_spec (x : json.Lexer) (c : U8) (h' : x.text.length < Usize.max) :
    json.in_escape x c ⦃ r => lexV r = inEscape (lexV x) c.bv ∧ r.text.length ≤ x.text.length + 1 ∧
      r.out.length ≤ x.out.length ⦄ := by
  unfold json.in_escape inEscape
  simp only [u8_toNat]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | (simp [lexV]; done) | simp [lexV, bytesV, ← i_post, v_post]

@[step] theorem digit_spec (c : U8) : json.digit c ⦃ r => r.val = digit c.val ∧ r.val ≤ 16 ⦄ := by
  unfold json.digit digit
  step*

@[step] theorem in_code_spec (x : json.Lexer) (c : U8) (h : x.mode.val ≤ 7) (h' : x.text.length < Usize.max) :
    json.in_code x c ⦃ r => lexV r = inCode (lexV x) c.bv ∧ r.text.length ≤ x.text.length + 1 ∧
      r.out.length ≤ x.out.length ⦄ := by
  unfold json.in_code inCode
  simp only [u8_toNat]
  step as ⟨d, hd, hd'⟩
  rw [← hd]
  split
  · simp_all [lexV]
  · rw [if_neg (show ¬ d.val = 16 by scalar_tac)]
    apply WP.spec_bind (Pₘ := fun i : U8 => i.val = if x.code.val < 8 then 16 * x.code.val + d.val else 255)
    · step*
    · intro i hi
      have hi' : (if (lexV x).code < 8 then 16 * (lexV x).code + d.val else 255) = i.val := hi.symm
      simp only [hi']
      clear hi hi'
      simp only [lexV]
      step*; split_ifs <;> first | (exfalso; scalar_tac) | simp [bytesV, v_post]

@[step] theorem lex_step_spec (x : json.Lexer) (c : U8) (h : x.out.length + 1 < Usize.max)
    (h' : x.text.length < Usize.max) :
    json.lex_step x c ⦃ r => lexV r = lexStep (lexV x) c.bv ∧ r.text.length ≤ x.text.length + 1 ∧
      r.out.length ≤ x.out.length + 2 ⦄ := by
  unfold json.lex_step lexStep
  have : (lexV x).mode = x.mode.val := rfl
  rw [this]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | exact ⟨by first | assumption | rfl, by omega, by omega⟩

@[step] theorem lex_spec (t : Slice U8) (h : t.length ≤ 65536) :
    json.lex t ⦃ r => r.map (·.val.map pieceV) = lex (bytesV t.val) ⦄ := by
  have l : json.lex_loop t ⟨0#u8, 0#u8, alloc.vec.Vec.new U8, alloc.vec.Vec.new json.Piece⟩ 0#usize ⦃ r =>
      lexV r = (bytesV t.val).foldl lexStep ⟨0, 0, [], []⟩ ∧ Small r t.length ⦄ := by
    unfold json.lex_loop
    apply loop.spec_decr_nat (fun p => t.length - p.2.val)
      (fun p => p.2.val ≤ t.length ∧ lexV p.1 = (bytesV (t.val.take p.2.val)).foldl lexStep ⟨0, 0, [], []⟩ ∧
        Small p.1 p.2.val)
    · rintro ⟨g, i⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      unfold json.lex_loop.body
      step*
      · refine ⟨by scalar_tac, ?_, ⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
        rw [i3_post, bytesV_take_succ _ _ (by scalar_tac), List.foldl_append, ← h2, x1_post, i2_post]; rfl
      · have e : i.val = t.val.length := by scalar_tac
        rw [e, List.take_length] at h2
        exact ⟨h2, by scalar_tac, by scalar_tac⟩
    · exact ⟨by simp, rfl, by simp [Small]⟩
  unfold json.lex lex
  step with l as ⟨x, hx, h1⟩
  obtain ⟨h1, h2⟩ := h1
  step as ⟨y, hy, _, _⟩
  rw [← hx, show (32#8 : Byte) = (32#u8).bv from rfl, ← hy]
  have : (lexV y).mode = y.mode.val := rfl
  simp only [this]
  step* <;> split_ifs <;> first | (exfalso; scalar_tac) | rfl

end Sylvanite.Impl.Tok.Text
