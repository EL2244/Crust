#!/usr/bin/env python3
"""lint.py [FILE or MODULE or FOLDER]...: flags source forms that could change what a statement means or skip the kernel.
A folder is one of modules, named from lean, from ties or from lean or theorems in note 000014.

It reads each file with a strict lexer: a comment, a string or a quoted name counts as one only in a form that Lean reads
the same way, and any other use of their marks is flagged. Then it searches the code for barred words, options,
attributes and imports. It is a list of known forms, and other forms that run code pass it. The checks of tools/lean read
object files alone, and some rules of the audit (Audit.lean) rest on the sources.
A file under Proof/ may declare a local notation and name one of the listed tactics, and nine files of note 000014 declare listed syntax. Programs lie in run/, which no module can import."""
import re, sys, os, unicodedata

MARK = re.compile('--|/-|-/|["\u00ab\u00bb]')
NEST = re.compile('-/|/-')
# One line and no inner quote mark. Braces pair and hold no quote mark or backslash, so an interpolated reading ends at the same place.
STRING = re.compile(r'''"(?:[^"\\\n{}\u00ab\u00bb]|\\[\\"ntr'{xu]|\{[^"'\\\n{}\u00ab\u00bb]*\})*"''')
NAME = re.compile("\u00ab[A-Za-z_][A-Za-z0-9_'!?]*\u00bb")
TOKEN = re.compile(r'''" ?[^\W\d][\w']* ?"''')
PLAIN = ('open', 'show', 'seal', 'until', 'prefix')  # keywords that serve as names of constructors, theorems and variables
# A run of name characters that does not start as a name may begin with the end of a token, a number or a char, so each tail of it is read as a word.
RUN = re.compile(r"""(?:(?<![ \n(\[{,\u27e8A-Za-z0-9_'!?.])|(?<=[^A-Za-z0-9_')\]]\.)|(?<![A-Za-z0-9_'!?.])(?=[0-9'!?])|(?<=\.)(?=[0-9'])|(?<=\[)(?=[PZS]?MOD))([A-Za-z0-9_'!?]+)((?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*)""")
NUMBER = re.compile(r'[0-9]+|0[xX][0-9a-fA-F]+')  # a run that is one whole number holds no word, and its tails would cost the square of its length
def tails(m):
    r = m.group(0); k = 1 if NUMBER.fullmatch(r) else len(r) if r[0].isdigit() else len(m.group(1))
    after = re.compile(r'(\s*[^\s\w]{1,2}\w*)?').match(m.string, m.end()).group(0).replace('\n', ' ')  # each tail keeps what follows the run
    return ''.join(' ' + r[j:] + after + ' ;' for j in range(k)) + ' ' + r
# A second reading of such runs keeps each tail next to the text that follows the run. Each reading sees forms that the other misses, so both are searched.
RUN2 = re.compile(r"""(?:(?<![ \n(\[{,\u27e8A-Za-z0-9_'!?.])|(?<=[^A-Za-z0-9_')\]]\.)|(?<![A-Za-z0-9_'!?.])(?=[0-9'!?]))([A-Za-z0-9_'!?]+)((?:\.[A-Za-z0-9_'!?]+)*)""")
def tails2(m):
    if NUMBER.fullmatch(m.group(0)): return m.group(0) + ' 0'
    r = m.group(0); k = len(r) if r[0].isdigit() else len(m.group(1))
    return r + ''.join(' ' + r[j:] for j in range(k))

def lex(s, strings=True):
    """Returns (code, problems). code has the lines of s, with comments blanked and guillemets gone; strings=False blanks strings too, and strings='braces' blanks those with no braces."""
    out = []; probs = []; i = 0; after = 0; n = len(s)
    blank = lambda a, b: re.sub(r'[^\n]', ' ', s[a:b])
    while True:
        m = MARK.search(s, i)
        if not m: out.append(s[i:]); break
        k = m.start(); c = m.group(0); out.append(s[i:k])
        # No token of Lean holds a space, so a mark after a space, a line break or a comment starts a token of its own.
        free = k == after or s[k-1] in ' \n'
        if c == '--' and free:
            j = s.find('\n', k); j = n if j < 0 else j; out.append(blank(k, j)); i = after = j; continue
        # Lean skips one character after /-, and comments after /-- and /-!, so a body may not open with a mark.
        if c == '/-' and free and not re.compile(r'/-/|/-[-!]([-/]|\s*(--|/-))').match(s, k):
            j = k + 3 if s[k+2:k+3] in ('-', '!') else k + 2; d = 1
            while d:
                x = NEST.search(s, j)
                if not x: j = n; break
                d += 1 if x.group(0) == '/-' else -1; j = x.end()
            if d: probs.append('unterminated comment')
            out.append(blank(k, j)); i = after = j; continue
        if c == '"' and (free or s[k-1] in '([\u27e8' or s[k-2:k] == 's!'):
            x = STRING.match(s, k)
            if x and not re.search('--|/-|-/', x.group(0)):
                out.append(x.group(0) if strings is True or strings and '{' in x.group(0) else '"' + blank(k + 1, x.end() - 1) + '"'); i = x.end(); continue
        if c == '\u00ab':
            x = NAME.match(s, k)
            if x:  # the name joins its neighbours at a dot alone
                out.append(('' if s[k-1:k] == '.' else ' ') + ('_' if x.group(0)[1:-1] in PLAIN else x.group(0)[1:-1]) + ('' if s[x.end():x.end()+1] == '.' else ' ')); i = x.end(); continue
        probs.append('mark outside the strict forms (of a comment, string or name, line %d)' % (s.count('\n', 0, k) + 1))
        out.append(s[k:]); break
    return ''.join(out), probs

# raw text, comments and strings included
RAW = [
    ('#exit', r'#exit'), ('#guard_msgs', r'#guard_msgs'),
    ('init attribute', r'(@\[|\battribute\s*\[)[^\]]*\b(init|builtin_init)\b'), ('set_option debug', r'\bset_option\s+debug|\bdebug\.'),
    ('sorryAx', r'sorryAx'), ('skipKernelTC', r'skipKernelTC'),
    ('include_str', r'include_str'),
    ('text that another parser reads', r'\bJsx\b|ProofWidgets|doc\.verso|docs_to_verso'),
    ('carriage return', r'\r'),  # Lean ends a line at a line feed alone, and many viewers also end it here
    ('look-alike letter', '[\u0391\u0392\u0395-\u0397\u0399\u039a\u039c\u039d\u039f\u03a1\u03a4\u03bf\u03f2\u03f3\u03f9\u0131\u212a\u212b\u03dc\u03fa\u1fbe]|[A-Za-z][\u03a5\u03a7]|[\u03a5\u03a7][A-Za-z]'),
    # After a parse error Lean goes on from the place of the error, which may lie in a comment or a string.
    ('a word that runs code', r'#eval|\b(run_(cmd|elab|meta|tac|conv)|by_elab|autoParam|macro_rules|elab_rules)|\bIO\.(FS|Process)\b|\b(save|write)Module'),
]
def unseen(c):
    """A control, format or space character other than the line feed and the plain space: it shows as nothing, or moves the text around it, as letters written from the right do."""
    return c not in ' \n\r' and (unicodedata.category(c)[0] in 'CZ' or unicodedata.bidirectional(c) in ('R', 'AL', 'AN'))
def source(path):
    """The text of a file as Lean reads it: CR LF ends a line, and a CR that stands alone stays."""
    with open(path, encoding='utf-8', newline='') as f: return f.read().replace('\r\n', '\n')
# code view. KW matches a keyword as a whole token and never as a part of a dotted name; the other rules match a part too.
KW = lambda words: r"(?<![.\w'])(" + words + r")(?![\w'])"
GROUP = r'\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)'  # brackets, three deep
WORDS = [
    ('sorry', KW('sorry') + r'|\bby[\s(]+(admit|stop)\b'), ('native', KW('native_decide') + r'|\+\s*native\b|' + r'\bnative\s*:=|[rR]educeBool|ofReduceNat|\breduceNat\b|trustCompiler|\bdecide\b(?:[^\n;]*|(?:\s*(?:[-+][\w.]+|\([^()]*\)))*\s*)\(\s*config\b|' + KW(r'bv_decide\w*|bv_check')),
    ('initialize', r'\b(builtin_)?initialize\b'),
    ('input and output', r'\b(E?IO|BaseIO|RealWorld|EStateM|to(Base|E)?IO\w*|\w*pickle\w*|\w*ModuleData\w*|FilePath|CompactedRegion)\b|(?<![\w`])``?[A-Za-z_]'),
    ('tactic that runs a term', KW(r'success_if_fail\w*|\w*lrat\w*|pi_(lower|upper)_bound') + r'|\(\s*config\s*:=\s*[^\s{]|\(\s*(oracle|simp_config|exfalso|revert|kernel)\s*:='),
    ('run_cmd', KW('run_cmd|run_elab|run_meta|run_tac|run_conv|by_elab')), ('elab', KW('elab|elab_rules|command_elab|term_elab')),
    ('macro', KW('macro|macro_rules')), ('syntax', KW(r'syntax|declare_\w+|register_\w+|binder_predicate|unif_hint')), ('notation', KW(r'notation\w*')),
    ('mixfix', KW('infix[lr]?|prefix|postfix')),
    ('eval', r"#(eval|guard(?!_msgs\b)|test|sample|html|widget|loogle|leansearch|search|statesearch|moogle)|\beval%|" + KW('polyrith|plausible|slim_check')),
    ('axiom', KW('axiom')), ('opaque', KW('opaque')), ('unsafe', KW(r'unsafe\w*')), ('implemented_by', KW('implemented_by|extern')),
    ('simproc', KW(r'(builtin_|cbv_)*d?simproc\w*')), ('meta monad', r'\b(CommandElabM|TermElabM|MetaM|CoreM|TacticM|MacroM|DelabM|CommandElab|TermElab|RuleTac|TacGen|set_library_suggestions)\b'),
    ('env access', r'\b(modifyEnv|setEnv|getEnv|addDecl\w*|addAndCompile|liftCoreM|liftTermElabM|liftMacroM|runTermElabM|ofKernelEnv|importModules|withImportModules)\b'),
    ('file or process access', r'\bIO\.(FS|Process|Prim)\b|\b(FS|Process)\.(writeFile|readFile|readBinFile|writeBinFile|Handle|createDir\w*|removeFile|removeDirAll|Stream|withFile|lines|realPath|exit|spawn|output|run)\b|(?<!\w\.)\bopen\b[^\n]*(\bIO\.(FS|Process|Prim)\b|\bProcess\b|\bPrim\b)|\b(writeFile|readFile|readBinFile|writeBinFile|removeFile|removeDirAll|createDir\w*|appPath|setStdout|setStderr|setStdin|withFile)\b|\bHandle\.mk\b'),
    ('meta namespace', r'\bLean\.(Elab|Meta|Parser|Compiler|Kernel|Environment|IR)\b|\b(Elab|Meta)\.(?!async\b)[A-Za-z]|(?<!\w\.)\bopen\b[^\n]*\b(Elab|Meta|Parser)\b'),
    # put and pass are lemmas on two predicates of this development that are called Lean
    ('library of meta programs', r'\bLean\.(?!(Order|RArray|Grind|Internal|Omega|put|pass)\b)|\b(theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+(Lean\.(?!(put|pass)\b)|(Std|Batteries|Mathlib|Init)\.)|\b(Aesop|Qq|Linarith|Lake)\.|\w(RuleTac|TacGen)\b|\bT?Syntax\b|(?<!import )\bMathlib\.(Meta|Util|Lean)\.|\bMathlib\.Linter\b|\bTextBased\b'),
    ('program in the options of a tactic', r'\b(discharger|preprocessors)\s*:=|\b(solve_by_elim|apply_rules|apply_assumption|n?linarith|exact\?|apply\?|aesop\w*)[!?*]*(\s*([-+][\w.]+|' + GROUP + r'))*\s*\(\s*(config|proc|suspend|discharge|preprocess\w*|oracle)\b'),
    ('message macros', KW(r'throw\w*Error\w*|logInfo\w*|logWarning\w*|logError\w*|dbg_trace|dbgTrace\w*') + r"|(?<![A-Za-z0-9_])trace\[|(?<![A-Za-z0-9_])(?!s!)[A-Za-z_][\w']*!\s*" + '"'),
    ('opened namespace', r'(?<!\w\.)\b(open|export|\w*namespace)\s(?:[\w. \x27!?\x80-\U0010ffff]|\n(?=\s))*?\b(IO|FS|Process|Prim|Elab|Meta|Parser|Lean|Aesop|Qq|Linarith|Lake)\b'),
    ('option', r'\bset_option\b(?!\s+(linter\.\w+|synthInstance\.\w+|exponentiation\.threshold|maxRecDepth|maxHeartbeats|Elab\.async|genSizeOf|genInjectivity|autoImplicit(?= false\s))\s'
        r'|\s+linter\.style\.(whitespace|setOption|longLine) false\s)'),  # the three lines that the translator from Rust writes in each header
    ('prelude or module', r'\A\s*(prelude|module)\b'),
]
ATTR_OK = {'simp', 'instance_reducible', 'implicit_reducible', 'reducible', 'irreducible', 'semireducible', 'instance', 'ext', 'inline', 'noinline', 'macro_inline', 'specialize', 'csimp',
    'simps', 'norm_cast', 'push_cast', 'elab_as_elim', 'refl', 'symm', 'trans', 'congr', 'gcongr',
    'mono', 'nolint', 'deprecated', 'inherit_doc', 'match_pattern', 'coe', 'fun_prop', 'default_instance', 'grind', 'eqns',
    'rust_loop', 'rust_loop_body', 'step', 'global_simps', 'scalar_tac_simps', 'discriminant', 'rust_trait_impl', 'nonrec', 'computed_field', 'pp_nodot',
    'trait_default'}  # the names from rust_loop on are attributes of Aeneas
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBRARIES = ('Mathlib', 'Batteries', 'Aeneas')
def folders(base):
    """The top folders that hold modules."""
    return sorted(d for d in os.listdir(base) if d[0].isupper() and os.path.isdir(os.path.join(base, d)))
TIES = set(folders(ROOT + '/ties')) if os.path.isdir(ROOT + '/ties') else set()
STANDARDS = os.path.normpath(ROOT + '/../../000014-standards/lean')  # its modules are read like ours, where ours import them
THEOREMS = os.path.normpath(ROOT + '/../../000014-standards/theorems')  # the same, for a library that lakefile.toml builds from there
SHARED = ['Forms', 'Standards', 'Theorems']
OURS = set(folders(ROOT)) | TIES | set(SHARED)
def import_ok(m):
    """A module may import this development, the standards and the libraries."""
    return m.split('.')[0] in OURS or m.split('.')[0] in LIBRARIES

def attrs(code, inner=False):
    out = []
    if inner: code = ' '.join(x for x in STRING.findall(code) if '{' in x)  # an interpolated string holds code
    for m in re.finditer(r'@\[|attribute\s*\[', code):
        j = m.end(); d = 1
        while j < len(code) and d: d += (code[j] == '[') - (code[j] == ']'); j += 1  # an argument may hold brackets
        for a in re.split(r',|\battr\s*:=', code[m.end():j]):  # (attr := x) puts the attribute x on what another attribute makes
            w = [x for x in re.findall(r'[A-Za-z_][A-Za-z0-9_]*', a) if x not in ('local', 'scoped', 'high', 'low', 'mid', 'default')]
            if w: out.append(w[0])
    return out

def header(code):
    """Returns (imports, problems). The header is the lines before the first non-blank line that is not 'import Name'."""
    lines = code.split('\n'); imps = []; probs = []; k = 0
    while k < len(lines):
        l = lines[k].strip()
        if l == '': k += 1; continue
        m = re.fullmatch(r'import\s+(' + IDENT + r')', l)
        if not m: break
        imps.append(m.group(1)); k += 1
    if re.search(r'(?<!\w\.)\bimport\b', '\n'.join(lines[k:]), re.A): probs.append('import: outside the header or not of the form "import Name"')
    if re.match(r'\s*(import|public|meta|module|prelude)', '\n'.join(lines[k:])): probs.append('import: a word that lake may read as part of the header')
    for i in imps:
        if not import_ok(i): probs.append('import: root not allowed: ' + i)
    return imps, probs

def imports(text):
    """The modules that the header imports. Only the text up to the last word 'import' is read."""
    k = text.rfind('import')
    while k >= 0 and text[k+6:k+7].isalpha(): k = text.rfind('import', 0, k)
    return header(lex(text[:text.find('\n', k) + 1 or None], False)[0])[0] if k >= 0 else []

TACTICS = ('inward', 'mute_walk', 'spare_walk', 'sizes', 'onward', 'positive', 'fresh')  # names that no library gives to a tactic; the last two serve the controls
def tactics(code):
    """Hides the word macro where a proof file names a new tactic: a listed name, no arguments, and one quotation with no hole."""
    for m in re.finditer(r'(?m)^macro "(\w+)" : tactic => `\(tactic\|', code):
        j = m.end(); d = 1
        while j < len(code) and d: d += (code[j] == '(') - (code[j] == ')'); j += 1
        if m.group(1) in TACTICS and not re.search('[$"\'`]\\(|[$"]|\'.\'', code[m.end():j]) and re.compile(r' *(\Z|\n\s*?(\Z|^(@\[|[a-z_]+ |(section|end)$)))', re.M).match(code, j) \
                and re.compile(r'\s*(\Z|@\[|(theorem|lemma|def|abbrev|instance|example|section|namespace|end|open|variable|private|macro|macro_rules)\b)').match(code, j):
            code = code[:m.start()] + '_tac_' + code[m.start() + 5:]
    return code

# Word for word: the one opaque constant, whose type fixes its value, and the syntax that the standards declare
SYMBOLS = {
    'Common.Seal': ['opaque identity : {f : (\u03b1 : Type) \u2192 \u03b1 \u2192 \u03b1 // f = fun _ x => x} := \u27e8_, rfl\u27e9'],
    'Standards.Basic': ['macro "bound" : tactic =>\n  `(tactic| first | assumption | omega | (simp +zetaDelta; done) | (simp +zetaDelta at *; omega) | grind)',
                        '@[inherit_doc] scoped infixl:70 " mod " => mod'],
    'Standards.Basic.Recompile': ['''macro "recompile " fs:ident* : command => do
  let cmds ← fs.mapM fun (f : Lean.Ident) => do
    let twin := Lean.mkIdentFrom f (f.getId ++ `again)
    let eq := Lean.mkIdentFrom f (f.getId ++ `eq_again)
    `(def $twin : type_of% @$f := by
        apply @Subtype.val _ (@$f = ·); apply @Subtype.mk _ (@$f = ·); delta $f; rfl
      @[csimp] theorem $eq : @$f = @$twin := by delta $twin; exact @Subtype.property _ (@$f = ·) _)
  return ⟨Lean.mkNullNode cmds⟩'''],
    'Standards.Fips197': ['@[inherit_doc] scoped infixr:73 (priority := high) " \u2022 " => mul'],
    'Standards.Fips202': ['scoped macro:max A:term noWs "[" x:term ", " y:term ", " z:term "]" : term =>\n  `($A[($x : Fin 5)][($y : Fin 5)][($z : Fin (w _))])'],
    'Standards.Fips203': ['scoped infixl:70 " \u00d7T " => MultiplyNTTs'],
    'Standards.Fips204': ['@[inherit_doc] scoped infixl:70 " mod\u00b1 " => modPM', '@[inherit_doc] scoped notation "\u2016" w "\u2016\u221e" => InfinityNorm.norm w'],
    'Standards.Modes': ['scoped macro "len(" X:term ")" : term => `(List.length ($X : Bits))'],
    'Standards.Rfc8017': ['@[inherit_doc] scoped notation:50 a:51 " \u2261 " b:51 " modulo " n:51 => Congruent a b n'],
    'Standards.Sp80038a': ['@[inherit_doc term] scoped macro:max X:term noWs "\u27e6" j:term "\u27e7" : term => `((term $X $j :))']}
QUOTED = {'Standards.Rfc8017': ' \u00absyntax\u00bb :', 'Standards.Sp800186': '\u00ab\u03bb\u00bb'}  # a keyword that the file quotes to name an instance or a variable
CLASHES = {'Fips197': '\u2022', 'Sp80038a': '\u27e6'}  # outside note 000014, a file that names such a standard, even in a comment, may not hold its symbol
def symbols(name, code):
    """Hides the listed declarations where a new one follows."""
    for s in SYMBOLS.get(name, []):
        code = re.sub(r'(?m)^%s(?=\s*^(theorem|def|abbrev|instance|section|end)\s)' % re.escape(s), lambda m: re.sub(r'[^\n]', ' ', s), code)
    return code.replace('Syntax', 'Form') if name in ('Standards.X690', 'Standards.Rfc8017', 'Standards.Sec1') else code  # a class of the first file

def lint(name, text):
    """Returns (imports, problems) for the module called name. text comes from source."""
    parts = name.split('.')
    if name in QUOTED: text = text.replace(QUOTED[name], re.sub(r'\w+', 'x', QUOTED[name]))
    code, lp = lex(text); probs = ['lint lex: ' + p for p in sorted(set(lp))]
    code = re.sub(r'\b_root_\.', ' ', code)
    if 'Proof' in parts: code = tactics(code)
    code = symbols(name, code)
    plain = code; code = RUN.sub(tails, ' ' + plain)[1:]; other = RUN2.sub(tails2, ' ' + plain)[1:]
    for k, r in RAW:
        if re.search(r, text, re.A) or re.search(r, code, re.A) or re.search(r, plain, re.A) or re.search(r, other, re.A): probs.append('lint raw: ' + k)
    if re.search(r'\S {40,}\S', text) or re.search(r'\S {200,}\S|^ {200,}\S', plain, re.M): probs.append('lint raw: text far to the right')
    if unicodedata.normalize('NFC', text) != text: probs.append('lint raw: a character that has a plainer form')
    probs += ['lint raw: unseen character U+%04X' % ord(c) for c in sorted(filter(unseen, set(text)))]
    for m in re.finditer(r'^local notation\b(.*?)(=>|\Z)', lex(text)[0], re.S | re.M):  # a new token is a word, so it holds no mark of a string, name or comment
        if '"' in TOKEN.sub('', m.group(1)): probs.append('lint code: notation token (line %d)' % (m.string.count('\n', 0, m.start()) + 1))
    code = re.sub(r'(?m)^local notation\b', 'local _notation_', code)   # a file-local notation (a pure syntax abbreviation, seen where it is read) is allowed
    plain = re.sub(r'(?m)^local notation\b', 'local _notation_', plain); other = re.sub(r'(?m)^local notation\b', 'local _notation_', other)
    if re.search(r"\|\s*(@\[.*\]\s*|(private|protected|public|meta|noncomputable|partial|nonrec)\s+)*^local _notation_", plain, re.M): probs.append('lint code: notation (local may be a name here)')
    for k, r in WORDS:
        m = re.search(r, plain, re.A) or re.search(r, code, re.A) or re.search(r, other, re.A)  # Lean takes few characters past ASCII into names, so each of them ends a word here
        if m: probs.append('lint code: %s (%s, line %d)' % (k, m.group(0).strip()[:30], m.string.count('\n', 0, m.start()) + 1))
    bad = sorted({a for a in attrs(plain, True) + attrs(lex(text, 'braces')[0]) + attrs(re.sub(r"(?<![\w'!?])'\['|']'", "' '", lex(text, False)[0])) if a not in ATTR_OK})
    if bad: probs.append('lint code: attribute (' + ','.join(bad) + ')')
    bare = lex(text, False)[0]; imps, hp = header(bare); probs += hp + [p for p in header(lex(text, 'braces')[0])[1] if p not in hp]
    if imps != imports(text): probs.append('import: the header has two readings')
    if parts[0] not in TIES: probs += ['import: %s lies in ties/, which this project does not build' % i for i in imps if i.split('.')[0] in TIES]
    if parts[0] not in SHARED and any(k in text and v in text for k, v in CLASHES.items()): probs.append('lint code: a standard whose symbol the libraries also use')
    if parts[0] != 'Theorems' and parts[:2] != ['Channels', 'Proof']: probs += ['import: %s serves Channels/Proof alone' % i for i in imps if i.split('.')[0] == 'Theorems']
    if any('\u00ab' in a and b.split()[:1] == ['import'] for a, b in zip(text.split('\n'), bare.split('\n'))): probs.append('import: name in guillemets')
    x = re.search(r'\b(theorem|lemma|def|abbrev|instance)\s+Lean\.', plain)  # at the root, such a name opens the library's namespace
    if x and (re.search(r'_root_\.\s*Lean\b', bare) or len(re.findall(r'(?m)^namespace ', plain[:x.start()])) != 1 or re.search(r'(?m)^end \w', plain[:plain.rfind('Lean.')])): probs.append('lint code: a name under Lean')
    if 'Proof' not in parts and re.search(r'(?m)^local notation\b', bare): probs.append('lint code: notation (local, outside Proof/)')
    return imps, probs

def sources(arg):
    """The (module, path) pairs that an argument names. A name gives the module and the folder that bear it."""
    if arg.endswith('.lean') and os.path.isfile(arg):
        p = os.path.abspath(arg); base = next((b for b in (ROOT + '/ties', ROOT, STANDARDS, THEOREMS) if p.startswith(b + '/')), os.path.dirname(p))
        return [(os.path.relpath(p, base)[:-5].replace('/', '.'), p)]
    parts = arg.split('.') if re.fullmatch(r'\w+(\.\w+)*', arg) else os.path.normpath(arg).removeprefix('ties/').split('/')
    for base in (ROOT, ROOT + '/ties', STANDARDS, THEOREMS) if parts[0] in OURS and '..' not in parts else ():
        p = os.path.join(base, *parts)
        if os.path.isfile(p + '.lean') or os.path.isdir(p):
            files = [p + '.lean'] * os.path.isfile(p + '.lean') + [os.path.join(r, f) for r, _, fs in os.walk(p) for f in fs if f.endswith('.lean')]
            return sorted((os.path.relpath(f, base)[:-5].replace('/', '.'), f) for f in files)
    sys.exit('no such file, and no such module or folder of modules: ' + arg)

if __name__ == '__main__':
    found = 0; files = [x for a in sys.argv[1:] or sorted(OURS - set(SHARED)) for x in sources(a)]
    for name, path in files:
        for p in lint(name, source(path))[1]: print(name + ': ' + p); found += 1
    print('lint: %d files, %d problems' % (len(files), found)); sys.exit(1 if found else 0)
