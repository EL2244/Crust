// decisions.cjs TYPESCRIPT PROJECT: prints [file, function, line, kind] for decisions.py.
const ts = require(process.argv[2]), path = require("path"), K = ts.SyntaxKind;
const config = ts.getParsedCommandLineOfConfigFile(process.argv[3] + "/tsconfig.json", {}, { ...ts.sys, onUnRecoverableConfigFileDiagnostic() {} });
const program = ts.createProgram(config.fileNames, config.options), types = program.getTypeChecker(), out = [];
const outside = d => program.isSourceFileDefaultLibrary(d.getSourceFile()) || d.getSourceFile().isDeclarationFile;
const BRANCH = new Set([K.IfStatement, K.ConditionalExpression, K.SwitchStatement, K.CaseClause, K.ForStatement, K.ForInStatement, K.ForOfStatement,
  K.WhileStatement, K.DoStatement, K.CatchClause, K.TryStatement, K.LabeledStatement, K.WithStatement, K.YieldExpression]);
const TEST = new Set([K.AmpersandAmpersandToken, K.BarBarToken, K.QuestionQuestionToken, K.EqualsEqualsToken, K.EqualsEqualsEqualsToken,
  K.ExclamationEqualsToken, K.ExclamationEqualsEqualsToken, K.LessThanToken, K.LessThanEqualsToken, K.GreaterThanToken,
  K.GreaterThanEqualsToken, K.InKeyword, K.InstanceOfKeyword]);
const scopeOf = n => ts.findAncestor(n.parent, x => ts.isFunctionLike(x) || ts.isSourceFile(x));
for (const file of program.getSourceFiles().filter(f => !f.isDeclarationFile)) {
  const note = (n, kind) => {
    const f = ts.findAncestor(n, x => ts.isFunctionLike(x) && !ts.isArrowFunction(x) && !ts.isFunctionExpression(x)), c = ts.findAncestor(n, ts.isClassLike);
    const name = [c?.name?.text, f && (f.name?.getText() ?? "constructor")].filter(Boolean).join(".") || "-";
    out.push([path.relative(".", file.fileName), name, file.getLineAndCharacterOfPosition(n.getStart()).line + 1, kind]);
  };
  const visit = n => {
    if (ts.isTypeNode(n) || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n) || ts.isImportDeclaration(n) || ts.isExportDeclaration(n)) return;
    if (BRANCH.has(n.kind) || n.questionDotToken || (ts.isParameter(n) || ts.isBindingElement(n)) && n.initializer) note(n, "branch");
    if (ts.isBinaryExpression(n) && TEST.has(n.operatorToken.kind)) note(n.operatorToken, "compare");
    if (ts.isPrefixUnaryExpression(n) && n.operator == K.ExclamationToken) note(n, "compare");
    if (ts.isBinaryExpression(n) && ts.isAssignmentOperator(n.operatorToken.kind) || n.kind == K.DeleteExpression ||
        (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && [K.PlusPlusToken, K.MinusMinusToken].includes(n.operator)) note(n, "write");
    if (ts.isPropertyDeclaration(n) || ts.isParameter(n) && n.modifiers?.length || ts.isClassStaticBlockDeclaration(n)) note(n, "field");
    if (ts.isVariableDeclaration(n) && (ts.isSourceFile(scopeOf(n)) || !(ts.getCombinedNodeFlags(n) & ts.NodeFlags.Const))) note(n, "variable");
    if (ts.isStatement(n) && !ts.isBlock(n) && !ts.isClassDeclaration(n) || ts.isVariableDeclaration(n) || ts.isBindingElement(n) || ts.isParameter(n)) note(n, "statement");
    if (ts.isElementAccessExpression(n) && !ts.isNumericLiteral(n.argumentExpression)) note(n, "index");
    if (ts.isTemplateLiteral(n)) { // text of several lines can be a script
      const line = p => file.getLineAndCharacterOfPosition(p).line;
      for (let l = line(n.getStart()) + 1; l <= line(n.getEnd()); l++) out.push([path.relative(".", file.fileName), "-", l + 1, "text"]);
    }
    if (ts.isMetaProperty(n) || n.kind == K.ImportKeyword) note(n, "import");
    if (ts.isIdentifier(n) && !ts.isDeclarationName(n)) {
      const s = types.getSymbolAtLocation(n), d = s?.declarations?.[0], member = ts.isPropertyAccessExpression(n.parent) && n.parent.name == n;
      if (!d) { if (n.text != "undefined") note(n, "untyped " + n.text); }
      else if (outside(d)) note(n, member ? (d.parent.name?.text ?? "") + "." + n.text : n.text);
      else if (ts.isImportSpecifier(d) || ts.isImportClause(d) || ts.isNamespaceImport(d)) {
        const e = types.getAliasedSymbol(s).declarations?.[0];
        note(n, e ? "to " + n.text : "import " + n.text);
      } else if (ts.isMethodDeclaration(d) || ts.isFunctionDeclaration(d) || ts.isAccessor(d)) note(n, "to " + [d.parent.name?.text, n.text].filter(Boolean).join("."));
      else if (member && (ts.isPropertyDeclaration(d) || ts.isParameter(d))) note(n, "this." + n.text);
      else if (ts.isMethodSignature(d) || ts.isCallExpression(n.parent.parent) && n.parent.parent.expression == n.parent && ts.isPropertySignature(d)) note(n, "call " + n.text);
      else if (ts.isVariableDeclaration(d) && !(ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const) && scopeOf(d) != scopeOf(n)) note(n, "captured " + n.text);
    }
    ts.forEachChild(n, visit);
  };
  visit(file);
}
console.log(JSON.stringify(out));
